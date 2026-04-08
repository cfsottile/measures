type Var = String

type MTy = [Type]
type MTe = [Term]

data Term = V (Var,Type)
          | L (Var,MTy) Term
          | A Term MTe
          | M Term MTe
-- Inv.:
-- * same variable not in two distintc L
-- * FV \cap BV empty

-- Términos
-- tI = L ("x",TMV "A") (V ("x", TMV "A"))
-- tK = L ("x",TMV "A") (L ("y",TMV "B") (V ("x", TMV "A")))
-- tS = L ("x", Arr (TMV "A") (Arr (TMV "B") (TMV "C")))
--     (L ("y", Arr (TMV "A") (TMV "B"))
--     (L ("z", TMV "A")
--       (A (A (V ("x", Arr (TMV "A") (Arr (TMV "B") (TMV "C"))))
--             (V ("z", TMV "A"))) (A (V ("y", Arr (TMV "A") (TMV "B"))) (V ("z", TMV "A"))))))
-- -- tY = L "f" (A (L "x" (A (V "f") (A (V "x") (V "x")))) (L "x" (A (V "f") (A (V "x") (V "x")))))
tyABA = Arr [TMV "A"] (Arr [TMV "B"] (TMV "A"))
tyCDC = Arr [TMV "C"] (Arr [TMV "D"] (TMV "C"))
tyABA_CDC_ABA = Arr [tyABA] (Arr [tyCDC] tyABA)
tyCDC_ABA_CDC = Arr [tyCDC] (Arr [tyABA] tyCDC)
-- lxyz = L ("x", tyABA_CDC_ABA)
--          (L ("y", tyABA)
--             (L ("z", tyCDC)
--                (A (A (V ("x", tyABA_CDC_ABA)) (V ("y",tyABA))) (V ("z",tyCDC)))))
tKp v a b = L (v,[a]) (L (v++"'",[b]) (V (v, a)))
-- tKKK = A (A (A lxyz (tKp tyABA tyCDC)) (tKp (TMV "A") (TMV "B"))) (tKp (TMV "C") (TMV "D"))

lxx = L ("x", [Arr [TMV "A"] (TMV "A"), TMV "A"])
        (A (V ("x", Arr [TMV "A"] (TMV "A"))) [V ("x", TMV "A")])
lxxx = L ("x", [tyABA_CDC_ABA, tyABA, tyCDC])
               (A (A (V ("x", tyABA_CDC_ABA)) [V ("x", tyABA)]) [V ("x", tyCDC)])
lxxx' = L ("x", [tyCDC_ABA_CDC, tyCDC, tyABA])
               (A (A (V ("x", tyCDC_ABA_CDC)) [V ("x", tyCDC)]) [V ("x", tyABA)])
tKKK = A lxxx [tKp "y" tyABA tyCDC, tKp "z" (TMV "A") (TMV "B"), tKp "w" (TMV "C") (TMV "D")]
tKKK' = A lxxx' [tKp "y" tyCDC tyABA, tKp "z" (TMV "C") (TMV "D"), tKp "w" (TMV "A") (TMV "B")]

instance Show Term where
    show (V (x,ty)) = x
    show l@(L (x,_) t) = "λ" ++ x ++ ":" ++ show (deg l) ++ ". " ++ show t
    -- show l@(L (x,mty) t) = "λ" ++ x ++ ":" ++ show mty ++ ". " ++ show t
    show (A l@(L x t1) t2) = "(" ++ show l ++ ") " ++ show t2
    show (A t1 mt2) = show t1 ++ " " ++ show mt2
    show (M t1 mt2) = "(" ++ show t1 ++ ")<" ++ show mt2 ++ ">"

subst :: Term -> [Term] -> Var -> Term
subst v@(V (x,ty)) ms y = if x == y then head (filter (\t -> typeOf t == [ty]) ms) else v
subst (L x t) ms y = L x (subst t ms y)
subst (A t1 mt2) ms y = A (subst t1 ms y) (map (\t -> subst t ms y) mt2)
subst (M t1 mt2) ms y = M (subst t1 ms y) (map (\t -> subst t ms y) mt2)

-- foldTerm :: ((Var,Type) -> a) -> ((Var,MTy) -> a -> a)
--          -> (a -> [a] -> a) -> (a -> a -> a)
--          -> Term -> a
-- foldTerm f _ _ _ (V x) = f x
-- foldTerm f g h i (L x t) = g x (foldTerm f g h i t)
-- foldTerm f g h i (A t1 t2) = h (foldTerm f g h i t1) (foldTerm f g h i t2)
-- foldTerm f g h i (M t1 t2) = i (foldTerm f g h i t1) (foldTerm f g h i t2)

data Type = TMV Var | Tau | Arr MTy Type deriving Eq

instance Show Type where
    show (TMV x) = x
    show Tau = "τ"
    -- show (Arr a@(Arr a1 a2) b) = "(" ++ show a ++ ")→" ++ show b
    show (Arr a b) = show a ++ "→" ++ show b

h :: Type -> Int
h (TMV _) = 0
h Tau = 0
h (Arr ma b) = 1 + max (maximum (map h ma)) (h b)

deg :: Term -> Int
deg (L (x,ty) t) = h (Arr ty (head (typeOf t)))
deg (M t _) = deg t

maxdeg :: Term -> Int
maxdeg (V (x,ty)) = 0
maxdeg (L x t) = maxdeg t
maxdeg (A l@(L (x,ty) t1) mt2) = maximum ([deg l, maxdeg t1] ++ map maxdeg mt2)
maxdeg (A t1 mt2) = max (maxdeg t1) (maximum (map maxdeg mt2))
maxdeg (M t1 mt2) = max (maxdeg t1) (maximum (map maxdeg mt2))

w :: Term -> Int
w (V _) = 0
w (L _ t) = w t
w (A t1 mt2) = w t1 + sum (map w mt2)
w (M t1 mt2) = 1 + w t1 + sum (map w mt2)

simpd :: Int -> Term -> Term
simpd d (V x) = V x
simpd d (L x t) = L x (simpd d t)
-- simpd d (A l@(L (x,ty) t1) t2) | deg l == d = subst (simpd d t1) (simpd d t2) x
simpd d (A t1 mt2) | isLamDist t1 && deg t1 == d =
      let (L (x,ty) t1', mems) = fromLamDist t1
       in toLamDist (M (subst (simpd d t1') (map (simpd d) mt2) x) (map (simpd d) mt2))
                    (map (map (simpd d)) mems)
simpd d (A t1 mt2) = A (simpd d t1) (map (simpd d) mt2)
simpd d (M t1 mt2) = M (simpd d t1) (map (simpd d) mt2)

isLamDist :: Term -> Bool
isLamDist (L _ _) = True
isLamDist (M t _) = isLamDist t
isLamDist _ = False

fromLamDist :: Term -> (Term, [MTe])
fromLamDist t@(L x _) = (t, [])
fromLamDist (M t1 mt2) = let (t, ms) = fromLamDist t1 in (t, mt2:ms)

toLamDist :: Term -> [MTe] -> Term
toLamDist t [] = t
toLamDist t (m:ms) = M (toLamDist t ms) m

simp :: Term -> Term
simp t = simp' (maxdeg t) t
    where simp' n t = if n == 0 then t else simp' (n-1) (simpd n t)

-- e :: Term -> Term
-- e = foldTerm V (\(x,ty) t -> L (x,TMV "") t) A M

-- type Env = [(Var,Type)]

typeOf :: Term -> MTy
typeOf t = fromJust (typeOf' t)

fromJust (Just x) = x

typeOf' :: Term -> Maybe MTy
typeOf' (V (x,ty)) = Just [ty]
typeOf' (L (x,mta) t) = typeOf' t >>= \[b] -> Just [Arr mta b]
typeOf' (A t1 mt2) = typeOf' t1 >>= \[Arr ma1 a2]
                -> Just (concat (map (fromJust . typeOf') mt2)) >>= \ma1'
                -> if ma1 == ma1' then Just [a2] else Nothing
typeOf' (M t1 mt2) = Just (concat (map (fromJust . typeOf') mt2)) >>= const (typeOf' t1)

-- typeOfM' :: MTe -> MTy
-- typeOfM' [t] = typeOfM' 

--------------------------------------------------------
----------------- Example 3.3.8 ------------------------
--------------------------------------------------------

-- (λx^{A->A,A}.x^A->A x^A){I^A->A I^A, I^A I^tau}
typA = Arr [Tau] Tau
typAtoA = Arr [typA] typA
x_A = V ("x", typA)
x_AtoA = V ("x", typAtoA)

id_tau = L ("x", [Tau]) (V ("x", Tau))
id_A = L ("x", [typA]) x_A
id_AtoA = L ("x", [typAtoA]) x_AtoA
lamx_xx = L ("x", [typAtoA, typA]) (A x_AtoA [x_A])

t = A lamx_xx [A id_AtoA [id_A], A id_A [id_tau]]
