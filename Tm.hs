import qualified Data.MultiSet as MS

type Var = String

data Term = V (Var,Type)
          | L (Var,Type) Term
          | A Term Term
          | M Term Term
          deriving (Eq,Ord)

instance Show Term where
    show (V (x,ty)) = x
    -- show (L (x,ty) l@(L _ _)) = "λ" ++ x ++ ":" ++ show ty ++ ". " ++ show l
         -- where show' (L (x',ty') t) = "λ" ++ x ++ ":" ++ show ty' ++ ". " ++ show' t
         --       show' t = show t
    -- show l@(L (x,ty) t) = "λ" ++ x ++ ":" ++ show (deg l) ++ ". " ++ show t
    show l@(L (x,ty) t) = "λ" ++ x ++ ":" ++ show ty ++ "." ++ show t
    show (A l@(L x t) y@(V _)) = "(" ++ show l ++ ") " ++ show y
    show (A l@(L x t1) t2) = "(" ++ show l ++ ") (" ++ show t2 ++ ")"
    show (A t1 y@(V _)) = show t1 ++ " " ++ show y
    show (A t1 t2) = show t1 ++ " (" ++ show t2 ++ ")"
    show (M t1 t2) = "(" ++ show t1 ++ ")<" ++ show t2 ++ ">"

fv :: Term -> [Var]
fv = foldTerm (\(x,ty) -> [x]) (\(x,ty) t -> filter (/= x) t) (++) (++)

subst :: Term -> Term -> Var -> Term
subst v@(V (x,ty)) t y = if x == y then t else v
subst l@(L (x,ty) t) s y | x == y = l
subst l@(L (x,ty) t) s y | elem x (fv s) = subst (L (x++x,ty) t) s y
subst l@(L x t) s y = L x (subst t s y)
subst (A t1 t2) s y = A (subst t1 s y) (subst t2 s y)
subst (M t1 t2) s y = M (subst t1 s y) (subst t2 s y)

foldTerm :: ((Var,Type) -> a) -> ((Var,Type) -> a -> a)
         -> (a -> a -> a) -> (a -> a -> a)
         -> Term -> a
foldTerm f _ _ _ (V x) = f x
foldTerm f g h i (L x t) = g x (foldTerm f g h i t)
foldTerm f g h i (A t1 t2) = h (foldTerm f g h i t1) (foldTerm f g h i t2)
foldTerm f g h i (M t1 t2) = i (foldTerm f g h i t1) (foldTerm f g h i t2)

-- data Type = TMV Var | Tau | Arr Type Type deriving Eq
data Type = Tau | Arr Type Type deriving (Eq,Ord)

instance Show Type where
    -- show (TMV x) = x
    show Tau = "τ"
    show (Arr a@(Arr a1 a2) b) = "(" ++ show a ++ ")→" ++ show b
    show (Arr a b) = show a ++ "→" ++ show b

h :: Type -> Int
-- h (TMV _) = 0
h Tau = 0
h (Arr a b) = 1 + max (h a) (h b)

deg :: Term -> Int
deg (L (x,ty) t) = h (Arr ty (typeOf t))
deg (M t _) = deg t
deg (A t1 _) = deg t1

maxdeg :: Term -> Int
maxdeg (V (x,ty)) = 0
maxdeg (L x t) = maxdeg t
maxdeg (A t1 t2) | isLamDist t1 =
      let (l@(L (x,ty) t1'), ms) = fromLamDist t1
       in maximum [deg l, maxdeg t1', maxdeg t2]
maxdeg (A t1 t2) = max (maxdeg t1) (maxdeg t2)
maxdeg (M t1 t2) = max (maxdeg t1) (maxdeg t2)

w :: Term -> Int
w (V _) = 0
w (L _ t) = w t
w (A t1 t2) = w t1 + w t2
w (M t1 t2) = 1 + w t1 + w t2

redexesAll :: Term -> [Term]
redexesAll (V x) = []
redexesAll (L x t) = redexesAll t
-- redexesAll (A l@(L (x,ty) t1) t2) | deg l == d = subst (redexesAll t1) (redexesAll t2) x
redexesAll t@(A t1 t2) | isLamDist t1 =
      let (L (x,ty) t1', ms) = fromLamDist t1
       in t : redexesAll t1' ++ redexesAll t2 ++ (concat $ redexesAll <$> ms)
redexesAll (A t1 t2) = (redexesAll t1) ++ (redexesAll t2)
redexesAll (M t1 t2) = (redexesAll t1) ++ (redexesAll t2)

redexes :: Int -> Term -> [Term]
redexes d (V x) = []
redexes d (L x t) = redexes d t
-- redexes d (A l@(L (x,ty) t1) t2) | deg l == d = subst (redexes d t1) (redexes d t2) x
redexes d t@(A t1 t2) | isLamDist t1 && deg t1 == d =
      let (L (x,ty) t1', ms) = fromLamDist t1
       in t : redexes d t1' ++ redexes d t2
redexes d (A t1 t2) = (redexes d t1) ++ (redexes d t2)
redexes d (M t1 t2) = (redexes d t1) ++ (redexes d t2)

simpd :: Int -> Term -> Term
simpd d (V x) = V x
simpd d (L x t) = L x (simpd d t)
-- simpd d (A l@(L (x,ty) t1) t2) | deg l == d = subst (simpd d t1) (simpd d t2) x
simpd d (A t1 t2) | isLamDist t1 && deg t1 == d =
      let (L (x,ty) t1', ms) = fromLamDist t1
          t1'' = simpd d t1'
          t2' = simpd d t2
       in toLamDist (M (subst t1'' t2' x) t2') (map (simpd d) ms)
simpd d (A t1 t2) = A (simpd d t1) (simpd d t2)
simpd d (M t1 t2) = M (simpd d t1) (simpd d t2)

isLamDist :: Term -> Bool
isLamDist (L _ _) = True
isLamDist (M t _) = isLamDist t
isLamDist _ = False

fromLamDist :: Term -> (Term, [Term])
fromLamDist t@(L x _) = (t, [])
fromLamDist (M t1 t2) = let (t, ms) = fromLamDist t1 in (t, t2:ms)

toLamDist :: Term -> [Term] -> Term
toLamDist t [] = t
toLamDist t (m:ms) = M (toLamDist t ms) m

simp :: Term -> Term
simp t = simp' (maxdeg t) t
    where simp' n t = if n == 0 then t else simp' (n-1) (simpd n t)

-- e :: Term -> Term
-- e = foldTerm V (\(x,ty) t -> L (x,TMV "") t) A M

-- type Env = [(Var,Type)]

typeOf :: Term -> Type
typeOf t = fromJust (typeOf' t)

fromJust (Just x) = x

typeOf' :: Term -> Maybe Type
typeOf' (V (x,ty)) = Just ty
typeOf' (L v@(x,ty) t) = typeOf' t >>= Just . Arr ty
typeOf' (A t1 t2) = typeOf' t1 >>= \(Arr a1 a2)
                -> typeOf' t2 >>= \a1'
                -> if a1 == a1' then Just a2 else Nothing
typeOf' (M t1 t2) = typeOf' t2 >>= const (typeOf' t1)

-- TURING

step :: Int -> Term -> [Term]
step d (V x) = []
step d (L x t) = L x <$> step d t
step d (A t1 t2) | isLamDist t1 && deg t1 == d =
      let (L (x,ty) t1', ms) = fromLamDist t1
          r = M (subst t1' t2 x) t2
          r1 = step d t1
          r2 = step d t2
          ms' = concat (map (step d) ms)
          s0 = toLamDist r ms
          s1 = A <$> r1 <*> [t2]
          s2 = A <$> [t1] <*> r2
       in s0 : s1 ++ s2
step d (A t1 t2) = (A <$> step d t1 <*> [t2]) ++ (A <$> [t1] <*> step d t2)
step d (M t1 t2) = (M <$> step d t1 <*> [t2]) ++ (M <$> [t1] <*> step d t2)

devs :: Int -> Term -> [Term]
devs d t =
  let steps = step d t
  in t : if null steps then [] else steps >>= devs d

data Redex = R Int Term deriving (Eq,Show)

rdxs :: Int -> Term -> [Redex]
rdxs d (V x) = []
rdxs d (L x t) = rdxs d t
-- rdxs d (A l@(L (x,ty) t1) t2) | deg l == d = subst (rdxs d t1) (rdxs d t2) x
rdxs d t@(A t1 t2) | isLamDist t1 && deg t1 <= d =
      let (L (x,ty) t1', ms) = fromLamDist t1
       in R (deg t1) t : rdxs d t1' ++ rdxs d t2 ++ (concat $ rdxs d <$> ms)
rdxs d (A t1 t2) = (rdxs d t1) ++ (rdxs d t2)
rdxs d (M t1 t2) = (rdxs d t1) ++ (rdxs d t2)

-- mR :: Int -> [Term] -> RSTm
-- mR d ts = RS d $ foldr (\t ms -> mT d t : ms) [] ts

-- mT :: Int -> Term -> MSTm
-- mT d t =
--   Ms d ((\(R d' r) -> (R d' r, mR (d'-1) (devs d' t))) <$> rdxs d t) t

-- m t = let d = maxdeg t in mT d t

data Rm = Rm Int Term (MS.MultiSet      Tm ) deriving (Eq,Ord)
data Tm = Tm Int Term (MS.MultiSet (Int,Rm)) deriving (Eq,Ord)

instance Show Rm where
  show (Rm d t ms) = " Rm " ++ show d ++ " " ++ show t ++ " " ++ show (MS.toAscOccurList ms)

instance Show Tm where
  show (Tm d t ms) = " Tm " ++ show d ++ " " ++ show t ++ " " ++ show (MS.toAscOccurList ms)

mr :: Int -> Term -> Rm
mr d t = Rm d t ms
  where ms = MS.fromList $ mt (d-1) <$> devs d t

mt :: Int -> Term -> Tm
mt n t = Tm n t ms
  where ms = MS.fromList $ (\(R d r) -> (d,mr d t)) <$> rdxs n t

ms :: Term -> Tm
ms t = let d = maxdeg t in mt d t

--------------------------------------------------------
----------------- Example 2.5.11 -----------------------
--------------------------------------------------------

-- Delta = λxτ→τ.xτ→τ(xτ→τzτ)
-- W = λyτ.wτ

s0 = (V ("x",Tau))
s1 = L ("x",Tau) (V ("x",Tau))
s2 = (V ("y",Tau))
s3 = A s1 s2
s4 = M (M s1 s3) s3
s5 = A s4 s2

tII = A s1 s2

bx = ("x",Arr Tau Tau)
vx = V bx
vz = V ("z",Tau)

sDelta = L bx (A vx (A vx vz))
by = ("y",Tau)
vw = V ("w",Tau)

sW = L by vw

t0 = A sDelta sW

-- Usage

-- ghci> ms t0
-- Tm 2 (λx:τ→τ.x (x z)) (λy:τ.w)
--   [((2,
--      Rm 2 (λx:τ→τ.x (x z)) (λy:τ.w)
--        [( Tm 1 (λx:τ→τ.x (x z)) (λy:τ.w) [],1),
--         ( Tm 1 ((λy:τ.w) ((λy:τ.w) z))<λy:τ.w>
--            [((1,
--             Rm 1 ((λy:τ.w) ((λy:τ.w) z))<λy:τ.w>
--               [( Tm 0 ((λy:τ.w) ((λy:τ.w) z))<λy:τ.w> [],1),
--                ( Tm 0 ((λy:τ.w) ((w)<z>))<λy:τ.w> [],1),
--                ( Tm 0 ((w)<(λy:τ.w) z>)<λy:τ.w> [],1),
--                ( Tm 0 ((w)<(w)<z>>)<λy:τ.w> [],2)]),
--             2)],1)]),
--      1)]
