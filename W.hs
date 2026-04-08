type Var = String

data Term = V (Var,Type)
          | L (Var,Type) Term
          | A Term Term
          | M Term Term

-- Términos
tI = L ("x",TMV "A") (V ("x", TMV "A"))
tK = L ("x",TMV "A") (L ("y",TMV "B") (V ("x", TMV "A")))
tS = L ("x", Arr (TMV "A") (Arr (TMV "B") (TMV "C")))
    (L ("y", Arr (TMV "A") (TMV "B"))
    (L ("z", TMV "A")
      (A (A (V ("x", Arr (TMV "A") (Arr (TMV "B") (TMV "C"))))
            (V ("z", TMV "A"))) (A (V ("y", Arr (TMV "A") (TMV "B"))) (V ("z", TMV "A"))))))
-- tY = L "f" (A (L "x" (A (V "f") (A (V "x") (V "x")))) (L "x" (A (V "f") (A (V "x") (V "x")))))
tyABA = Arr (TMV "A") (Arr (TMV "B") (TMV "A"))
tyCDC = Arr (TMV "C") (Arr (TMV "D") (TMV "C"))
tyABA_CDC_ABA = Arr (tyABA) (Arr (tyCDC) (tyABA))
lxyz = L ("x", tyABA_CDC_ABA)
         (L ("y", tyABA)
            (L ("z", tyCDC)
               (A (A (V ("x", tyABA_CDC_ABA)) (V ("y",tyABA))) (V ("z",tyCDC)))))
tKp v a b = L (v,a) (L (v++"'",b) (V (v, a)))
tKKK = A (A (A lxyz (tKp "xx" tyABA tyCDC)) (tKp "yy" (TMV "A") (TMV "B"))) (tKp "zz" (TMV "C") (TMV "D"))

instance Show Term where
    show (V (x,ty)) = x
    -- show (L (x,ty) l@(L _ _)) = "λ" ++ x ++ ":" ++ show ty ++ ". " ++ show l
         -- where show' (L (x',ty') t) = "λ" ++ x ++ ":" ++ show ty' ++ ". " ++ show' t
         --       show' t = show t
    -- show l@(L (x,ty) t) = "λ" ++ x ++ ":" ++ show (deg l) ++ ". " ++ show t
    show l@(L (x,ty) t) = "λ" ++ x ++ ":" ++ show ty ++ ". " ++ show t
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

data Type = TMV Var | Tau | Arr Type Type deriving Eq

instance Show Type where
    show (TMV x) = x
    show Tau = "τ"
    show (Arr a@(Arr a1 a2) b) = "(" ++ show a ++ ")→" ++ show b
    show (Arr a b) = show a ++ "→" ++ show b

h :: Type -> Int
h (TMV _) = 0
h Tau = 0
h (Arr a b) = 1 + max (h a) (h b)

deg :: Term -> Int
deg (L (x,ty) t) = h (Arr ty (typeOf t))
deg (M t _) = deg t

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
       in t : redexesAll t1' ++ redexesAll t2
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

e :: Term -> Term
e = foldTerm V (\(x,ty) t -> L (x,TMV "") t) A M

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


-- tKKK
-- (λx:5. λy:4. λz:3. x y z) (λx:4. λy:3. x) (λx:2. λy:1. x) (λx:2. λy:1. x)

-- redexesAll tKKK
-- [(λx:5. λy:4. λz:3. x y z) (λx:4. λy:3. x)]

-- simpd 5 tKKK
-- (λy:4. λz:3. (λx:4. λy:3. x) y z)<λx:4. λy:3. x> (λx:2. λy:1. x) (λx:2. λy:1. x)

-- redexesAll $ simpd 5 tKKK
-- [(λy:4. λz:3. (λx:4. λy:3. x) y z)<λx:4. λy:3. x> (λx:2. λy:1. x),(λx:4. λy:3. x) y]

-- simpd 4 $ simpd 5 tKKK
-- ((λz:3. (λyy:3. λx:2. λy:1. x)<λx:2. λy:1. x> z)<λx:2. λy:1. x>)<λx:4. λy:3. x> (λx:2. λy:1. x)

-- redexesAll $ simpd 4 $ simpd 5 tKKK
-- [((λz:3. (λyy:3. λx:2. λy:1. x)<λx:2. λy:1. x> z)<λx:2. λy:1. x>)<λx:4. λy:3. x> (λx:2. λy:1. x),(λyy:3. λx:2. λy:1. x)<λx:2. λy:1. x> z]

-- simpd 3 $ simpd 4 $ simpd 5 tKKK
-- (((((λx:2. λy:1. x)<λx:2. λy:1. x>)<λx:2. λy:1. x>)<λx:2. λy:1. x>)<λx:2. λy:1. x>)<λx:4. λy:3. x>

-- redexesAll $ simpd 3 $ simpd 4 $ simpd 5 tKKK
-- []


-- tKKK
-- (λx:5. λy:4. λz:3. x y z) (λxx:4. λxx':3. xx) (λyy:2. λyy':1. yy) (λzz:2. λzz':1. zz)

-- simpd 5 tKKK
-- (λy:4. λz:3. (λxx:4. λxx':3. xx) y z)<λxx:4. λxx':3. xx> (λyy:2. λyy':1. yy) (λzz:2. λzz':1. zz)

-- redexesAll $ simpd 5 tKKK
-- [(λy:4. λz:3. (λxx:4. λxx':3. xx) y z)<λxx:4. λxx':3. xx> (λyy:2. λyy':1. yy),
-- (λxx:4. λxx':3. xx) y]

-- simpd 4 $ simpd 5 tKKK
-- ((λz:3. (λxx':3. λyy:2. λyy':1. yy)<λyy:2. λyy':1. yy> z)<λyy:2. λyy':1. yy>)<λxx:4. λxx':3. xx> (λzz:2. λzz':1. zz)

-- redexesAll $ simpd 4 $ simpd 5 tKKK
-- [((λz:3. (λxx':3. λyy:2. λyy':1. yy)<λyy:2. λyy':1. yy> z)<λyy:2. λyy':1. yy>)<λxx:4. λxx':3. xx> (λzz:2. λzz':1. zz),
-- (λxx':3. λyy:2. λyy':1. yy)<λyy:2. λyy':1. yy> z]

-- simpd 3 $ simpd 4 $ simpd 5 tKKK
-- (((((λyy:2. λyy':1. yy)<λzz:2. λzz':1. zz>)<λyy:2. λyy':1. yy>)<λzz:2. λzz':1. zz>)<λyy:2. λyy':1. yy>)<λxx:4. λxx':3. xx>

-- redexesAll $ simpd 3 $ simpd 4 $ simpd 5 tKKK
-- []

--------------------------------------------------------
----------------- Example 2.4.21 -----------------------
--------------------------------------------------------

-- M = (λxτ.yτ→τ→τxτxτ)((λxτ→τ.xτ→τzτ)fτ→τ)
lamx_yxx = L ("x", Tau) (A (A (V ("y", Arr Tau (Arr Tau Tau))) (V ("x", Tau))) (V ("x", Tau)))
lamx_xz = L ("w", Arr Tau Tau) (A (V ("w", Arr Tau Tau)) (V ("z", Tau)))
tM = A lamx_yxx (A lamx_xz (V ("f", Arr Tau Tau)))

-- N = (λx.yxx)(fz)
tN = A lamx_yxx (A (V ("f", Arr Tau Tau)) (V ("z", Tau)))
