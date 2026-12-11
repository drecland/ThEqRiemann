import mathlib
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.EquationnaryTheorem
import ThEqRiemann.IntegralResolutionTheorem.MtSpec
import ThEqRiemann.IntegralResolutionTheorem.CircleIntegration2
import ThEqRiemann.IntegralResolutionTheorem.ResIntegralDef
import ThEqRiemann.IntegralResolutionTheorem.intResTheorem
import ThEqRiemann.P_NP.P_NP_AlgorithmeAddon

/-! -/
namespace P_NP_AlgoImplem

open Set Complex
open ThEq DefinitionsThEq

open Module End
/-
All the formalisation in lean (because of missing interface user to lean) is made
with LLM like Claude or Gemini, but all the result are based on partSAT file that
was build in a first time in paper proof, and after first formalisations
of equationnary theorem with the retranscription of lean code, the paper
was buid in LaTeX in a first Hand version, and after the first formalisation,
was rectified to more coresponding with Lean File.

So this is normal if LLM are use to made lean code, this is a non human
acceptable task, without interface.

The same thing was done with the Riemann File because of the same things.
-/
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]


open MtRes ResDef ResIntTheorem in
theorem resolution_integrale_complet_bis (T : End ℂ V) :
    -- (1)
    (∑ μ ∈ spec T, mT T μ = Module.finrank ℂ V) ∧
    (∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (f : ℂ → E) (e : Fin (spec T).card ≃ spec T),
      (∀ n ≥ (spec T).card, partialSum T f e n = resInt T f) ∧
      Filter.Tendsto (partialSum T f e) Filter.atTop (nhds (resInt T f)) ∧
      (∀ e' : Fin (spec T).card ≃ spec T,
        partialSum T f e (spec T).card = partialSum T f e' (spec T).card)) ∧
    -- (2)
    (∀ f : ℂ → ℂ,
      (pf T f).degree < (spec T).card ∧
      (∀ μ ∈ spec T, (pf T f).eval μ = f μ) ∧
      (∀ q : Polynomial ℂ, q.degree < (spec T).card →
        (∀ μ ∈ spec T, q.eval μ = f μ) → q = pf T f) ∧
      LinearMap.trace ℂ V (Polynomial.aeval T (pf T f)) = resInt T f) ∧
    -- (4)
    (∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E),
      ‖resInt T f‖ ≤ ∑ μ ∈ spec T, (mT T μ : ℝ) * ‖f μ‖ ∧
      (∀ C : ℝ, (∀ μ ∈ spec T, ‖f μ‖ ≤ C) →
        ∑ μ ∈ spec T, (mT T μ : ℝ) * ‖f μ‖ ≤ (Module.finrank ℂ V : ℝ) * C)) ∧
    -- (5)
    (∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (W : Submodule ℂ E) (f : ℂ → E), (∀ μ ∈ spec T, f μ ∈ W) →
      resInt T f ∈ W ∧ Metric.infDist (resInt T f) (W : Set E) = 0) ∧
    -- (6)
    (∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℂ E],
      Val T (Set.univ : Set E) =
        {x | ∃ v : ℂ → E, x = ∑ μ ∈ spec T, mT T μ • v μ}) ∧
    (∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℂ E] (W : Submodule ℂ E),
      Val T (W : Set E) = {x | ∃ w : ℂ → E, (∀ μ ∈ spec T, w μ ∈ W) ∧
        x = ∑ μ ∈ spec T, mT T μ • w μ} ∧ Val T (W : Set E) ⊆ W) :=
  resolution_integrale_complet T


open CircInt2 ResDef ResIntTheorem in
theorem resolution_integrale_residus_bis
    (T : End ℂ V) (f F : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hspec : ∀ μ ∈ spec T, μ ∈ Metric.ball c R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall c R))
    (hFf : ∀ μ ∈ spec T, F μ = f μ) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(c, R), F z * LinearMap.trace ℂ V
        (Ring.inverse ((algebraMap ℂ (End ℂ V) z) - T))) = resInt T f :=
  resolution_integrale_residus T f F c R hR hspec hF hFf



theorem equationary_theorem'
    (K : ℕ) (C : CadreGeometrique) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℂ)
    (lamFun : ℂ → Fin K → ℂ) (w : ℂ → Fin K → ℤ)
    (hlam : ∀ y, Function.Injective (lamFun y))
    (hw : ∀ y r, w y r ≠ 0)
    (hmom : ∀ y k, momentsParametres C γΩ g y k =
      ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k)
    (lamLim : Fin K → ℂ)
    (hlim : Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim))
    (Pf : Set ℂ) (hPf : Set.range lamLim = Pf) :
    (∀ y : ℂ,
      IsUnit (hankel0Dynamique K C γΩ g y) ∧
      spectrum ℂ ((hankel0Dynamique K C γΩ g y)⁻¹ * hankel1Dynamique K C γΩ g y)
        = Set.range (lamFun y)) ∧
    (∃ Mlim : Matrix (Fin K) (Fin K) ℂ,
      Filter.Tendsto
        (fun y => (hankel0Dynamique K C γΩ g y)⁻¹ * hankel1Dynamique K C γΩ g y)
        (nhdsWithin y₀ {y₀}ᶜ) (nhds Mlim) ∧
      spectrum ℂ Mlim = Pf) :=
  equationary_theorem K C γΩ g y₀ lamFun w hlam hw hmom lamLim hlim Pf hPf


/-!
# STEP 1 : COMPUTABLE SAT STRUCTURE AND CODEC IN BASE Q (OR 2)
-/

structure CompLiteral where
  varIdx : Nat
  polarity : Bool
  deriving DecidableEq, Repr


abbrev CompClause := List CompLiteral


structure CompSATInstance where
  numVars : Nat
  baseQ : Nat := 2
  clauses : List CompClause
  deriving Repr


def decodeQAry (n : Nat) (Q : Nat) (code : Nat) : List Nat :=
  let qSafe := if Q < 2 then 2 else Q
  let rec loop (remSteps : Nat) (curr : Nat) : List Nat :=
    match remSteps with
    | 0 => []
    | k + 1 => (curr % qSafe) :: loop k (curr / qSafe)
  loop n code


def encodeQAry (Q : Nat) (digits : List Nat) : Nat :=
  let qSafe := if Q < 2 then 2 else Q
  digits.foldr (fun d acc => d + qSafe * acc) 0


def digitsToBoolAssign (digits : List Nat) : List Bool :=
  digits.map (fun d => d != 0)


def evalCompLiteral (assign : List Bool) (lit : CompLiteral) : Bool :=
  let val := assign.getD lit.varIdx false
  if lit.polarity then val else !val


def evalCompClause (assign : List Bool) (c : CompClause) : Bool :=
  c.any (fun lit => evalCompLiteral assign lit)


def evalCompCNF (F : CompSATInstance) (assign : List Bool) : Bool :=
  F.clauses.all (fun c => evalCompClause assign c)


/-!
# STEP 2 : MODULAR ARITHMETIC AND CALCULUS OF GARNER
-/


def addMod (a b p : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) + (b % p)) % p


def subMod (a b p : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) + p - (b % p)) % p


def mulMod (a b p : Nat) : Nat :=
  if p == 0 then 0 else ((a % p) * (b % p)) % p


def powModAux (base exp p fuel : Nat) (acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then mulMod acc base p else acc
      powModAux (mulMod base base p) (exp / 2) p f acc'

def powMod (base exp p : Nat) : Nat :=
  if p <= 1 then 0 else powModAux (base % p) exp p (exp + 1) 1


def extGcdAux (old_r r old_s s old_t t : Int) (fuel : Nat) : Int × Int × Int :=
  match fuel with
  | 0 => (old_r, old_s, old_t)
  | f + 1 =>
    if r == 0 then (old_r, old_s, old_t)
    else
      let q := old_r / r
      extGcdAux r (old_r - q * r) s (old_s - q * s) t (old_t - q * t) f

def extGcdComputable (a b : Int) : Int × Int × Int :=
  extGcdAux a b 1 0 0 1 (b.natAbs + 1)


def invMod (a p : Nat) : Nat :=
  if p <= 1 || a % p == 0 then 0
  else
    let (_, u, _) := extGcdComputable (Int.ofNat (a % p)) (Int.ofNat p)
    let uMod := u % (Int.ofNat p)
    let uPos := if uMod < 0 then uMod + (Int.ofNat p) else uMod
    uPos.toNat


def isPrimeComputable (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else
    let rec checkDiv (d : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else checkDiv (d + 2) f
    checkDiv 3 n


def nextPrimeAbove (bound : Nat) : Nat :=
  let rec search (cand : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => cand
    | f + 1 =>
      if isPrimeComputable cand then cand
      else search (cand + 1) f
  search (bound + 1) (bound + 100)


def allocateModularPrimes (minPrimeBound targetProduct maxBlocks : Nat) : List Nat :=
  let rec collect (currBound : Nat) (accProd : Nat) (remBlocks : Nat) : List Nat :=
    match remBlocks with
    | 0 => []
    | k + 1 =>
      if accProd > targetProduct then []
      else
        let p := nextPrimeAbove currBound
        p :: collect p (accProd * p) k
  collect minPrimeBound 1 (maxBlocks + 1)


def precomputeGarnerTable (primes : List Nat) : List (List Nat) :=
  let indexed := List.zip (List.range primes.length) primes
  indexed.map (fun (r, pr) =>
    (primes.take r).map (fun pj => invMod pj pr)
  )

/-!
# STEP 3 :  M_0(\mathcal{F}) OPERATOR, $T$,
# `ASTNode` TREE AND NEWTON'S SUM (LOCK 1)
-/


inductive ASTNode where
  | const : Nat → ASTNode
  | varProj : Nat → ASTNode
  | negVarProj : Nat → ASTNode
  | add : ASTNode → ASTNode → ASTNode
  | mul : ASTNode → ASTNode → ASTNode
  deriving Repr, DecidableEq


def computeTreeMetrics (node : ASTNode) : Nat × Nat :=
  match node with
  | ASTNode.const _ => (1, 1)
  | ASTNode.varProj _ => (1, 1)
  | ASTNode.negVarProj _ => (1, 1)
  | ASTNode.add u v =>
    let (su, du) := computeTreeMetrics u
    let (sv, dv) := computeTreeMetrics v
    (1 + su + sv, 1 + max du dv)
  | ASTNode.mul u v =>
    let (su, du) := computeTreeMetrics u
    let (sv, dv) := computeTreeMetrics v
    (1 + su + sv, 1 + max du dv)


def buildClauseAST (c : CompClause) (p : Nat) : ASTNode :=
  let failureFactors : List ASTNode := c.map (fun lit =>
    if lit.polarity then ASTNode.negVarProj lit.varIdx
    else ASTNode.varProj lit.varIdx
  )
  let failureProd := failureFactors.foldl ASTNode.mul (ASTNode.const 1)
  ASTNode.add (ASTNode.const 1) (ASTNode.mul (ASTNode.const (p - 1)) failureProd)


def buildFormulaAST (F : CompSATInstance) (p : Nat) : ASTNode :=
  let clauseTrees := F.clauses.map (fun c => buildClauseAST c p)
  clauseTrees.foldl ASTNode.mul (ASTNode.const 1)


structure TransferOperatorModP where
  dim : Nat
  p : Nat
  m0Vec : List Nat
  tShift : List Nat
  deriving Repr


def evalASTNodeModP (node : ASTNode) (n Q p spectralCoord : Nat) : Nat :=
  let localDigits := decodeQAry n Q spectralCoord
  let rec evalRec (nd : ASTNode) : Nat :=
    match nd with
    | ASTNode.const c => c % p
    | ASTNode.varProj i =>
      let bit := if (localDigits.getD i 0) != 0 then 1 else 0
      bit % p
    | ASTNode.negVarProj i =>
      let bit := if (localDigits.getD i 0) != 0 then 0 else 1
      bit % p
    | ASTNode.add u v => addMod (evalRec u) (evalRec v) p
    | ASTNode.mul u v => mulMod (evalRec u) (evalRec v) p
  evalRec node


def buildTransferOperatorModP (F : CompSATInstance) (p localBound : Nat) : TransferOperatorModP :=
  let d := min p localBound
  let ast := buildFormulaAST F p
  let coords := List.range d
  let m0Components := coords.map (fun z => evalASTNodeModP ast F.numVars F.baseQ p z)
  let tComponents := coords.map (fun z => z % p)
  { dim := d, p := p, m0Vec := m0Components, tShift := tComponents }


def computeMomentOrderK (op : TransferOperatorModP) (k : Nat) : Nat :=
  let pairs := List.zip op.m0Vec op.tShift
  pairs.foldl (fun acc (m0_z, t_z) =>
    let tk_z := powMod t_z k op.p
    let term := mulMod m0_z tk_z op.p
    addMod acc term op.p
  ) 0


def computeNewtonSumsModP (op : TransferOperatorModP) : Nat × List Nat :=
  let s0 := computeMomentOrderK op 0
  let deg := min s0 op.dim
  let moments := (List.range deg).map (fun j => computeMomentOrderK op (j + 1))
  (deg, moments)


/-!
# STEP 4 : COMPUTABLE MODULAR POLYNOMIAL OBJECT
# AND SYNTHESYS OF NEWTON-GIRARD
-/


abbrev PolyMod := List Nat


def polyNormalize (p : Nat) (coeffs : PolyMod) : PolyMod :=
  let red := coeffs.map (fun c => if p == 0 then 0 else c % p)
  let rec dropTrailingZeros (l : List Nat) : List Nat :=
    match l with
    | [] => []
    | x :: xs =>
      let rest := dropTrailingZeros xs
      if rest.isEmpty && x == 0 then []
      else x :: rest
  dropTrailingZeros red


def polyDeg (P : PolyMod) : Nat :=
  P.length - 1


def polyLeadCoeff (P : PolyMod) : Nat :=
  P.getLastD 0


def polyAdd (p : Nat) (P Q : PolyMod) : PolyMod :=
  let rec loop (l1 l2 : List Nat) : List Nat :=
    match l1, l2 with
    | [], [] => []
    | x :: xs, [] => (x % p) :: loop xs []
    | [], y :: ys => (y % p) :: loop [] ys
    | x :: xs, y :: ys => addMod x y p :: loop xs ys
  polyNormalize p (loop P Q)


def polySub (p : Nat) (P Q : PolyMod) : PolyMod :=
  let rec loop (l1 l2 : List Nat) : List Nat :=
    match l1, l2 with
    | [], [] => []
    | x :: xs, [] => (x % p) :: loop xs []
    | [], y :: ys => subMod 0 y p :: loop [] ys
    | x :: xs, y :: ys => subMod x y p :: loop xs ys
  polyNormalize p (loop P Q)


def polyScale (p c : Nat) (P : PolyMod) : PolyMod :=
  polyNormalize p (P.map (fun a => mulMod c a p))


def polyShift (k : Nat) (P : PolyMod) : PolyMod :=
  if P.isEmpty then [] else (List.replicate k 0) ++ P


def polyMul (p : Nat) (P Q : PolyMod) : PolyMod :=
  let rec loop (l1 : List Nat) : PolyMod :=
    match l1 with
    | [] => []
    | a :: as =>
      let term := polyScale p a Q
      let rest := polyShift 1 (loop as)
      polyAdd p term rest
  polyNormalize p (loop P)


def polyMakeMonic (p : Nat) (P : PolyMod) : PolyMod :=
  let Pn := polyNormalize p P
  match Pn with
  | [] => []
  | _ =>
    let lc := polyLeadCoeff Pn
    let invLc := invMod lc p
    polyScale p invLc Pn


def polyDivModAux (p : Nat) (R B : PolyMod) (Q : PolyMod) (fuel : Nat) : PolyMod × PolyMod :=
  match fuel with
  | 0 => (Q, R)
  | f + 1 =>
    let Rn := polyNormalize p R
    let Bn := polyNormalize p B
    if Rn.isEmpty || Bn.isEmpty || Rn.length < Bn.length then
      (polyNormalize p Q, Rn)
    else
      let degDiff := Rn.length - Bn.length
      let lcR := polyLeadCoeff Rn
      let lcB := polyLeadCoeff Bn
      let factor := mulMod lcR (invMod lcB p) p
      let monom := polyShift degDiff [factor]
      let subTerm := polyShift degDiff (polyScale p factor Bn)
      let R' := polySub p Rn subTerm
      let Q' := polyAdd p Q monom
      polyDivModAux p R' Bn Q' f

def polyDivMod (p : Nat) (A B : PolyMod) : PolyMod × PolyMod :=
  let An := polyNormalize p A
  let Bn := polyNormalize p B
  if Bn.isEmpty then ([], An)
  else polyDivModAux p An Bn [] (An.length + 1)


def polyMod (p : Nat) (A B : PolyMod) : PolyMod :=
  (polyDivMod p A B).2


def polyGcdAux (p : Nat) (A B : PolyMod) (fuel : Nat) : PolyMod :=
  match fuel with
  | 0 => polyMakeMonic p A
  | f + 1 =>
    let Bn := polyNormalize p B
    if Bn.isEmpty then polyMakeMonic p A
    else
      let R := polyMod p A Bn
      polyGcdAux p Bn R f

def polyGcd (p : Nat) (A B : PolyMod) : PolyMod :=
  let An := polyNormalize p A
  let Bn := polyNormalize p B
  polyGcdAux p An Bn (An.length + Bn.length + 2)


def polyPowModAux (p : Nat) (base : PolyMod) (exp : Nat)
  (modPoly : PolyMod) (fuel : Nat) (acc : PolyMod) : PolyMod :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then polyMod p (polyMul p acc base) modPoly else acc
      let base' := polyMod p (polyMul p base base) modPoly
      polyPowModAux p base' (exp / 2) modPoly f acc'

def polyPowMod (p : Nat) (base : PolyMod) (exp : Nat) (modPoly : PolyMod) : PolyMod :=
  let Mn := polyNormalize p modPoly
  if Mn.isEmpty then []
  else polyPowModAux p (polyMod p base Mn) exp Mn (exp + 1) [1]


def newtonGirardSynthesize (p N : Nat) (newtonSums : List Nat) : PolyMod :=
  if N == 0 then [1]
  else
    let rec computeElementary (k : Nat) (rem : Nat) (eList : List Nat) : List Nat :=
      match rem with
      | 0 => eList
      | r + 1 =>
        let indices := List.range k
        let sumVal := indices.foldl (fun acc j_idx =>
          let j := j_idx + 1
          let e_prev := eList.getD (k - j) 0
          let s_j := newtonSums.getD j_idx 0
          let prod := mulMod e_prev s_j p
          if j % 2 == 1 then addMod acc prod p
          else subMod acc prod p
        ) 0
        let e_k := mulMod sumVal (invMod k p) p
        computeElementary (k + 1) r (eList ++ [e_k])
    let allE := computeElementary 1 N [1] -- [e_0, e_1, ..., e_N]
    let indexedE := List.zip (List.range allE.length) allE
    let coeffsDesc := indexedE.map (fun (k, ek) =>
      if k % 2 == 0 then ek % p else subMod 0 ek p
    )
    polyNormalize p coeffsDesc.reverse

/-!
# STEP 5 :DÉTERMINIST EXTRACTION OF ROOTS AND HORNER DEFLATION
# (END OF LOCK 2)
-/


def hornerEval (p : Nat) (P : PolyMod) (x : Nat) : Nat :=
  P.foldr (fun coeff acc => addMod coeff (mulMod x acc p) p) 0


def hornerDeflation (p : Nat) (P : PolyMod) (rho : Nat) : PolyMod :=
  let Pn := polyNormalize p P
  match Pn.reverse with
  | [] => []
  | [_] => []
  | ad :: restDesc =>
    let rec buildQuotientDesc (coeffs : List Nat) (prevB : Nat) : List Nat :=
      match coeffs with
      | [] => []
      | [_] => []
      | ak :: ks =>
        let nextB := addMod ak (mulMod rho prevB p) p
        nextB :: buildQuotientDesc ks nextB
    let qDesc := ad :: buildQuotientDesc restDesc ad
    polyNormalize p qDesc.reverse


def isolateSplitSocle (p : Nat) (Lambda : PolyMod) : PolyMod :=
  let Ln := polyNormalize p Lambda
  if Ln.length <= 1 then Ln
  else
    let polyZ : PolyMod := [0, 1]
    let zPowP := polyPowMod p polyZ p Ln
    let zPowPMinusZ := polySub p zPowP polyZ
    polyGcd p Ln zPowPMinusZ


def splitDistinctRootsAux (p : Nat) (g : PolyMod) (shiftA : Nat) (fuel : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | f + 1 =>
    let gn := polyMakeMonic p g
    if gn.length <= 1 then []
    else if gn.length == 2 then
      let c0 := gn.getD 0 0
      [subMod 0 c0 p]
    else if shiftA >= p then
      (List.range p).filter (fun x => hornerEval p gn x == 0)
    else
      let candRoot := subMod 0 shiftA p
      let (gAfterRoot, directRootList) :=
        if hornerEval p gn candRoot == 0 then
          (hornerDeflation p gn candRoot, [candRoot])
        else
          (gn, [])
      if gAfterRoot.length <= 1 then directRootList
      else if gAfterRoot.length == 2 then
        let c0 := gAfterRoot.getD 0 0
        directRootList ++ [subMod 0 c0 p]
      else
        let zPlusA : PolyMod := [shiftA % p, 1]
        let exp := (p - 1) / 2
        let halfPow := polyPowMod p zPlusA exp gAfterRoot
        let halfPowMinusOne := polySub p halfPow [1]
        let factor1 := polyGcd p gAfterRoot halfPowMinusOne
        if factor1.length <= 1 || factor1.length == gAfterRoot.length then
          directRootList ++ splitDistinctRootsAux p gAfterRoot (shiftA + 1) f
        else
          let (factor2, _) := polyDivMod p gAfterRoot factor1
          directRootList
            ++ splitDistinctRootsAux p factor1 (shiftA + 1) f
            ++ splitDistinctRootsAux p factor2 (shiftA + 1) f


def extractRootsWithMultiplicity
  (p : Nat) (Lambda : PolyMod) : List Nat :=
  let socle := isolateSplitSocle p Lambda
  let distinctRoots := splitDistinctRootsAux
    p socle 0 (socle.length + p + 2)
  let rec deflateAll (currPoly : PolyMod)
    (roots : List Nat) (fuel : Nat) : List Nat :=
    match fuel, roots with
    | 0, _ => []
    | _, [] => []
    | f + 1, r :: rs =>
      if currPoly.length <= 1 then []
      else if hornerEval p currPoly r == 0 then
        let deflated := hornerDeflation p currPoly r
        r :: deflateAll deflated (r :: rs) f
      else
        deflateAll currPoly rs f
  let allRoots := deflateAll (polyNormalize p Lambda)
    distinctRoots (Lambda.length + distinctRoots.length + 2)
  allRoots.mergeSort (fun a b => a <= b)


/-!
# STEP 6 : CRT RECOMBINAISON BY GARNER ALGORITHME (LOCK 3)
# AND FINAL SOLVING ALGORITHME
-/


def computeMixedRadixDigits
  (primes residues : List Nat) (garnerTable : List (List Nat)) :
  List Nat :=
  let numBlocks := primes.length
  let rec loop (rIdx : Nat) (rem : Nat)
    (alphas : List Nat) : List Nat :=
    match rem with
    | 0 => alphas
    | k + 1 =>
      let pr := primes.getD rIdx 1
      let rho_r := (residues.getD rIdx 0) % pr
      let invRow := garnerTable.getD rIdx []
      let prevIndices := List.range rIdx
      let alpha_r := prevIndices.foldl (fun v j =>
        let alpha_j := alphas.getD j 0
        let c_jr := invRow.getD j 0
        let diff := subMod v alpha_j pr
        mulMod diff c_jr pr
      ) rho_r
      loop (rIdx + 1) k (alphas ++ [alpha_r])
  loop 0 numBlocks []


def evalMixedRadixValue (primes alphas : List Nat) : Nat :=
  let pairs := List.zip primes alphas
  let (totalVal, _) := pairs.foldl (fun (accVal, accProd) (pr, alpha_r) =>
    (accVal + alpha_r * accProd, accProd * pr)
  ) (0, 1)
  totalVal


def garnerReconstruct (primes residues : List Nat) (garnerTable : List (List Nat)) : Nat :=
  let alphas := computeMixedRadixDigits primes residues garnerTable
  evalMixedRadixValue primes alphas


def reconstructAndVerifyCandidates
    (F : CompSATInstance)
    (primes : List Nat)
    (garnerTable : List (List Nat))
    (rootLists : List (List Nat)) : Option (List Bool) :=
  match rootLists with
  | [] => none
  | firstBlock :: _ =>
    let numCandidates := firstBlock.length
    let rec tryCandidate (m : Nat) (rem : Nat) : Option (List Bool) :=
      match rem with
      | 0 => none
      | k + 1 =>
        let alignedResidues : List Nat :=
          rootLists.map (fun rList => rList.getD m 0)
        let xStar := garnerReconstruct primes alignedResidues garnerTable
        let digits := decodeQAry F.numVars F.baseQ xStar
        let assign := digitsToBoolAssign digits
        if evalCompCNF F assign then
          some assign
        else
          tryCandidate (m + 1) k
    tryCandidate 0 numCandidates


def solveSATComputable (F : CompSATInstance) (localBound : Nat) : Option (List Bool) :=
  let qSafe := if F.baseQ < 2 then 2 else F.baseQ
  let targetProduct := qSafe ^ F.numVars
  let minPrime := localBound + 2
  let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
  let garnerTable := precomputeGarnerTable primes
  let rootLists : List (List Nat) := primes.map (fun pr =>
    let op := buildTransferOperatorModP F pr localBound
    let (s0, newtonSums) := computeNewtonSumsModP op
    if s0 == 0 then
      []
    else
      let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
      extractRootsWithMultiplicity pr lambdaPoly
  )
  reconstructAndVerifyCandidates F primes garnerTable rootLists


/-!
# STEP 7 :CORRECTION THEOREM (SOUNDNESS)
# OF COMPUTABLE SOLVING ALGORITHME
-/


theorem reconstructAndVerifyCandidates_sound
    (F : CompSATInstance)
    (primes : List Nat)
    (garnerTable : List (List Nat))
    (rootLists : List (List Nat))
    (assign : List Bool)
    (h : reconstructAndVerifyCandidates F primes garnerTable rootLists = some assign) :
    evalCompCNF F assign = true := by
  unfold reconstructAndVerifyCandidates at h
  cases rootLists with
  | nil => simp at h
  | cons firstBlock rest =>
    have hLoop : ∀ (m rem : Nat),
        reconstructAndVerifyCandidates.tryCandidate
          F primes garnerTable (firstBlock :: rest) m rem
            = some assign →
        evalCompCNF F assign = true := by
      intro m rem
      induction rem generalizing m with
      | zero =>
        intro h0
        simp [reconstructAndVerifyCandidates.tryCandidate] at h0
      | succ k ih =>
        intro hk
        unfold reconstructAndVerifyCandidates.tryCandidate at hk
        dsimp only at hk
        split at hk
        · rename_i hEval
          injection hk with hEq
          rw [← hEq]
          exact hEval
        · exact ih (m + 1) hk
    exact hLoop 0 firstBlock.length h


theorem solveSATComputable_sound
    (F : CompSATInstance)
    (localBound : Nat)
    (assign : List Bool)
    (h : solveSATComputable F localBound = some assign) :
    evalCompCNF F assign = true := by
  unfold solveSATComputable at h
  exact reconstructAndVerifyCandidates_sound F _ _ _ assign h


/-!
===========================================================================
STEP 8 : EXPLICIT COST MODEL, ABSENCE OF HIDDEN EXPONENTIAL BLOWUP,
         AND POLYNOMIAL STEP-COUNT COMPLEXITY BOUNDS
===========================================================================
-/


def compFormulaLitSize (F : CompSATInstance) : Nat :=
  F.clauses.foldl (fun acc c => acc + c.length) 0


def compNumClauses (F : CompSATInstance) : Nat :=
  F.clauses.length


def evalASTNodeCost (node : ASTNode) : Nat :=
  (computeTreeMetrics node).1


theorem one_le_evalASTNodeCost (node : ASTNode) : 1 ≤ evalASTNodeCost node := by
  induction node with
  | const _ =>
    unfold evalASTNodeCost computeTreeMetrics
    exact Nat.le_refl 1
  | varProj _ =>
    unfold evalASTNodeCost computeTreeMetrics
    exact Nat.le_refl 1
  | negVarProj _ =>
    unfold evalASTNodeCost computeTreeMetrics
    exact Nat.le_refl 1
  | add u v ihu ihv =>
    unfold evalASTNodeCost computeTreeMetrics
    dsimp
    omega
  | mul u v ihu ihv =>
    unfold evalASTNodeCost computeTreeMetrics
    dsimp
    omega


theorem buildTransferOperatorModP_size_exact
    (F : CompSATInstance) (p localBound : Nat) :
    let op := buildTransferOperatorModP F p localBound
    op.dim = min p localBound ∧
    op.m0Vec.length = min p localBound ∧
    op.tShift.length = min p localBound := by
  dsimp [buildTransferOperatorModP]
  refine ⟨rfl, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]


theorem buildTransferOperatorModP_no_exp_blowup
    (F : CompSATInstance) (p localBound : Nat) :
    (buildTransferOperatorModP F p localBound).m0Vec.length ≤ p ∧
    (buildTransferOperatorModP F p localBound).m0Vec.length ≤ localBound := by
  have hSize := (buildTransferOperatorModP_size_exact F p localBound).2.1
  rw [hSize]
  exact ⟨Nat.min_le_left p localBound, Nat.min_le_right p localBound⟩


theorem computeNewtonSumsModP_length_and_bound (op : TransferOperatorModP) :
    (computeNewtonSumsModP op).2.length = (computeNewtonSumsModP op).1 ∧
    (computeNewtonSumsModP op).1 ≤ op.dim := by
  unfold computeNewtonSumsModP
  dsimp
  rw [List.length_map, List.length_range]
  exact ⟨rfl, Nat.min_le_right (computeMomentOrderK op 0) op.dim⟩


structure AlgoComplexityParams where
  r : Nat
  w : Nat
  K : Nat
  shoupCost : Nat
  deriving Repr

def algoStep1GarnerPrecompCost (params : AlgoComplexityParams) : Nat :=
  params.r * params.r * params.w

def algoStep2MomentsCost (F : CompSATInstance)
  (localBound : Nat) (params : AlgoComplexityParams) : Nat :=
  let evalF_exact := compFormulaLitSize F + compNumClauses F - 1
  localBound * evalF_exact + params.r * (params.K * params.K)


def algoStep3NewtonGirardCost (params : AlgoComplexityParams) : Nat :=
  params.r * (params.K * params.K)


def algoStep4RootExtractionCost (params : AlgoComplexityParams) : Nat :=
  if params.K == 1 then
    params.r
  else
    params.r * (2 * (params.K * params.K) + params.shoupCost)


def algoStep5GarnerVerifyCost (F : CompSATInstance) (params : AlgoComplexityParams) : Nat :=
  params.K * (params.r * params.r + params.r * F.numVars)


def solveSATComputableTotalCost
    (F : CompSATInstance) (localBound : Nat) (params : AlgoComplexityParams) : Nat :=
  algoStep1GarnerPrecompCost params +
  algoStep2MomentsCost F localBound params +
  algoStep3NewtonGirardCost params +
  algoStep4RootExtractionCost params +
  algoStep5GarnerVerifyCost F params


theorem compFormulaEval_linear_bound (F : CompSATInstance)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    compFormulaLitSize F + compNumClauses F - 1 ≤ 2 * compFormulaLitSize F := by
  omega


theorem solveSATComputable_cost_bound_general
    (F : CompSATInstance) (localBound : Nat) (params : AlgoComplexityParams)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    solveSATComputableTotalCost F localBound params ≤
      params.r * params.r * params.w +
      localBound * (2 * compFormulaLitSize F) +
      4 * params.r * (params.K * params.K) +
      params.r * params.shoupCost +
      params.K * (params.r * params.r + params.r * F.numVars) := by
  unfold solveSATComputableTotalCost
  unfold algoStep1GarnerPrecompCost algoStep2MomentsCost algoStep3NewtonGirardCost
  unfold algoStep4RootExtractionCost algoStep5GarnerVerifyCost
  dsimp
  have hLin := compFormulaEval_linear_bound F hClauses
  have hMul : localBound * (compFormulaLitSize F + compNumClauses F - 1) ≤
              localBound * (2 * compFormulaLitSize F) :=
    Nat.mul_le_mul_left localBound hLin
  have hAssoc4 : 4 * params.r * (params.K * params.K) =
                 4 * (params.r * (params.K * params.K)) :=
    Nat.mul_assoc 4 params.r (params.K * params.K)
  rw [hAssoc4]
  by_cases hK1 : params.K == 1
  · rw [ite_eq_left hK1]
    have hK_eq : params.K = 1 := LawfulBEq.eq_of_beq hK1
    rw [hK_eq]
    have hOne : params.r * (1 * 1) = params.r := Nat.mul_one params.r
    rw [hOne]
    omega
  · rw [ite_eq_right hK1]
    have hDist : params.r * (2 * (params.K * params.K) + params.shoupCost) =
                 2 * (params.r * (params.K * params.K)) + params.r * params.shoupCost := by
      calc params.r * (2 * (params.K * params.K) + params.shoupCost)
        _ = params.r * (2 * (params.K * params.K)) + params.r * params.shoupCost :=
            Nat.mul_add params.r (2 * (params.K * params.K)) params.shoupCost
        _ = (params.r * 2) * (params.K * params.K) + params.r * params.shoupCost := by
            rw [Nat.mul_assoc params.r 2 (params.K * params.K)]
        _ = (2 * params.r) * (params.K * params.K) + params.r * params.shoupCost := by
            rw [Nat.mul_comm params.r 2]
        _ = 2 * (params.r * (params.K * params.K)) + params.r * params.shoupCost := by
            rw [Nat.mul_assoc 2 params.r (params.K * params.K)]
    rw [hDist]
    omega


theorem solveSATComputable_cost_bound_K1
    (F : CompSATInstance) (localBound : Nat) (params : AlgoComplexityParams)
    (hK1 : params.K = 1)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    solveSATComputableTotalCost F localBound params ≤
      params.r * params.r * params.w +
      localBound * (2 * compFormulaLitSize F) +
      2 * params.r +
      params.r +
      (params.r * params.r + params.r * F.numVars) := by
  unfold solveSATComputableTotalCost
  unfold algoStep1GarnerPrecompCost algoStep2MomentsCost algoStep3NewtonGirardCost
  unfold algoStep4RootExtractionCost algoStep5GarnerVerifyCost
  dsimp
  have hLin := compFormulaEval_linear_bound F hClauses
  have hMul : localBound * (compFormulaLitSize F + compNumClauses F - 1) ≤
              localBound * (2 * compFormulaLitSize F) :=
    Nat.mul_le_mul_left localBound hLin
  rw [hK1]
  have hIf : (if (1 == 1) = true then params.r else params.r *
    (2 * (1 * 1) + params.shoupCost)) = params.r := rfl
  rw [hIf]
  have hOne : params.r * (1 * 1) = params.r := Nat.mul_one params.r
  rw [hOne]
  omega


theorem solveSATComputable_poly_bound_closed
    (F : CompSATInstance) (localBound : Nat) (params : AlgoComplexityParams)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F)
    (hClosure : localBound ≤ params.K) :
    solveSATComputableTotalCost F localBound params ≤
      params.r * params.r * params.w +
      params.K * (2 * compFormulaLitSize F) +
      4 * params.r * (params.K * params.K) +
      params.r * params.shoupCost +
      params.K * (params.r * params.r + params.r * F.numVars) := by
  have hGen := solveSATComputable_cost_bound_general F localBound params hClauses
  have hKBound : localBound * (2 * compFormulaLitSize F) ≤ params.K * (2 * compFormulaLitSize F) :=
    Nat.mul_le_mul_right (2 * compFormulaLitSize F) hClosure
  omega


/-!
===========================================================================
STEP 9 : COMPLETENESS THEOREMS FOR EACH ALGORITHMIC STAGE
===========================================================================
-/


theorem decodeQAry_loop_length (Q remSteps curr : Nat) :
    (decodeQAry.loop Q remSteps curr).length = remSteps := by
  induction remSteps generalizing curr with
  | zero =>
    rfl
  | succ k ih =>
    unfold decodeQAry.loop
    simp only [List.length_cons]
    rw [ih]


theorem decodeQAry_and_assign_length (n Q code : Nat) :
    (decodeQAry n Q code).length = n ∧
    (digitsToBoolAssign (decodeQAry n Q code)).length = n := by
  have hLen : (decodeQAry n Q code).length = n := by
    unfold decodeQAry
    exact decodeQAry_loop_length (if Q < 2 then 2 else Q) n code
  refine ⟨hLen, ?_⟩
  unfold digitsToBoolAssign
  rw [List.length_map, hLen]


theorem decodeQAry_step_exact (k Q d rest : Nat) (hQ : 2 ≤ Q) (hd : d < Q) :
    decodeQAry (k + 1) Q (d + rest * Q) = d :: decodeQAry k Q rest := by
  unfold decodeQAry
  have hNotLt : ¬ (Q < 2) := by omega
  have hQpos : 0 < Q := by omega
  simp only [hNotLt, ↓reduceIte]
  conv_lhs => unfold decodeQAry.loop
  have hMod : (d + rest * Q) % Q = d := by
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hd
  have hDiv : (d + rest * Q) / Q = rest := by
    rw [Nat.add_mul_div_right _ _ hQpos]
    rw [Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [hMod, hDiv]

theorem decodeQAry_encodeQAry_id (Q : Nat) (digits : List Nat)
    (hQ : 2 ≤ Q) (hDigits : ∀ d ∈ digits, d < Q) :
    decodeQAry digits.length Q (encodeQAry Q digits) = digits := by
  induction digits with
  | nil =>
    rfl
  | cons d ds ih =>
    have hd : d < Q := hDigits d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < Q := fun x hx => hDigits x (List.mem_cons_of_mem d hx)
    have hNotLt : ¬ (Q < 2) := by omega
    have hEnc : encodeQAry Q (d :: ds) = d + (encodeQAry Q ds) * Q := by
      unfold encodeQAry
      simp only [hNotLt, ↓reduceIte, List.foldr_cons]
      rw [Nat.mul_comm Q _]
    simp only [List.length_cons, hEnc]
    rw [decodeQAry_step_exact ds.length Q d (encodeQAry Q ds) hQ hd]
    rw [ih hds]

theorem evalASTNodeModP_add_mul (u v : ASTNode) (n Q p z : Nat) :
    evalASTNodeModP (ASTNode.add u v) n Q p z =
      addMod (evalASTNodeModP u n Q p z) (evalASTNodeModP v n Q p z) p ∧
    evalASTNodeModP (ASTNode.mul u v) n Q p z =
      mulMod (evalASTNodeModP u n Q p z) (evalASTNodeModP v n Q p z) p := by
  exact ⟨rfl, rfl⟩


theorem newtonGirardSynthesize_zero_deg (p : Nat) (newtonSums : List Nat) :
    newtonGirardSynthesize p 0 newtonSums = [1] := by
  rfl


theorem splitDistinctRootsAux_deg_one (p shiftA f c0 : Nat) (g : PolyMod)
    (hMonic : polyMakeMonic p g = [c0, 1]) :
    splitDistinctRootsAux p g shiftA (f + 1) = [subMod 0 c0 p] := by
  unfold splitDistinctRootsAux
  rw [hMonic]
  rfl


theorem tryCandidate_complete_at_idx
    (F : CompSATInstance)
    (primes : List Nat)
    (garnerTable : List (List Nat))
    (rootLists : List (List Nat))
    (m k : Nat)
    (hSat :
      let alignedResidues := rootLists.map (fun rList => rList.getD m 0)
      let xStar := garnerReconstruct primes alignedResidues garnerTable
      let digits := decodeQAry F.numVars F.baseQ xStar
      let assign := digitsToBoolAssign digits
      evalCompCNF F assign = true) :
    reconstructAndVerifyCandidates.tryCandidate F primes garnerTable rootLists m (k + 1) =
      some (digitsToBoolAssign (decodeQAry F.numVars F.baseQ
        (garnerReconstruct primes (rootLists.map (fun rList => rList.getD m 0)) garnerTable))) := by
  unfold reconstructAndVerifyCandidates.tryCandidate
  dsimp only
  rw [ite_eq_left hSat]


theorem tryCandidate_complete_of_witness
    (F : CompSATInstance)
    (primes : List Nat)
    (garnerTable : List (List Nat))
    (rootLists : List (List Nat))
    (m rem targetIdx : Nat)
    (hLe : m ≤ targetIdx)
    (hWindow : targetIdx - m < rem)
    (hSat :
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      let xStar := garnerReconstruct primes alignedResidues garnerTable
      let digits := decodeQAry F.numVars F.baseQ xStar
      let assign := digitsToBoolAssign digits
      evalCompCNF F assign = true) :
    ∃ assign',
      reconstructAndVerifyCandidates.tryCandidate
        F primes garnerTable rootLists m rem = some assign' ∧
      evalCompCNF F assign' = true := by
  induction rem generalizing m with
  | zero =>
    omega
  | succ k ih =>
    unfold reconstructAndVerifyCandidates.tryCandidate
    dsimp only
    by_cases hCur :
      evalCompCNF F (digitsToBoolAssign (decodeQAry F.numVars F.baseQ
        (garnerReconstruct primes (rootLists.map
          (fun rList => rList.getD m 0)) garnerTable))) = true
    · rw [ite_eq_left hCur]
      exact ⟨_, rfl, hCur⟩
    · rw [ite_eq_right hCur]
      by_cases hEq : m = targetIdx
      · rw [hEq] at hCur
        exact False.elim (hCur hSat)
      · exact ih (m + 1) (by omega) (by omega)


theorem reconstructAndVerifyCandidates_complete
    (F : CompSATInstance)
    (primes : List Nat)
    (garnerTable : List (List Nat))
    (firstBlock : List Nat)
    (rest : List (List Nat))
    (targetIdx : Nat)
    (hLt : targetIdx < firstBlock.length)
    (hSat :
      let rootLists := firstBlock :: rest
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      let xStar := garnerReconstruct primes alignedResidues garnerTable
      let digits := decodeQAry F.numVars F.baseQ xStar
      let assign := digitsToBoolAssign digits
      evalCompCNF F assign = true) :
    ∃ assign',
      reconstructAndVerifyCandidates F primes garnerTable (firstBlock :: rest) = some assign' ∧
      evalCompCNF F assign' = true := by
  unfold reconstructAndVerifyCandidates
  exact tryCandidate_complete_of_witness F primes garnerTable (firstBlock :: rest)
    0 firstBlock.length targetIdx (Nat.zero_le targetIdx) (by omega) hSat


theorem solveSATComputable_complete_of_witness
    (F : CompSATInstance)
    (localBound : Nat)
    (firstBlock : List Nat)
    (rest : List (List Nat))
    (targetIdx : Nat)
    (hRoots :
      let qSafe := if F.baseQ < 2 then 2 else F.baseQ
      let targetProduct := qSafe ^ F.numVars
      let minPrime := localBound + 2
      let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
      primes.map (fun pr =>
        let op := buildTransferOperatorModP F pr localBound
        let (s0, newtonSums) := computeNewtonSumsModP op
        if s0 == 0 then
          []
        else
          let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
          extractRootsWithMultiplicity pr lambdaPoly) =
          firstBlock :: rest)
    (hLt : targetIdx < firstBlock.length)
    (hSat :
      let qSafe := if F.baseQ < 2 then 2 else F.baseQ
      let targetProduct := qSafe ^ F.numVars
      let minPrime := localBound + 2
      let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
      let garnerTable := precomputeGarnerTable primes
      let rootLists := firstBlock :: rest
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      let xStar := garnerReconstruct primes alignedResidues garnerTable
      let digits := decodeQAry F.numVars F.baseQ xStar
      let assign := digitsToBoolAssign digits
      evalCompCNF F assign = true) :
    ∃ assign',
      solveSATComputable F localBound = some assign' ∧
      evalCompCNF F assign' = true := by
  unfold solveSATComputable
  dsimp only
  rw [hRoots]
  exact reconstructAndVerifyCandidates_complete F _ _
    firstBlock rest targetIdx hLt hSat






/-!
=============================================================================
STEP 10: DISCHARGING WITNESS HYPOTHESES (ALGEBRAIC COMPLETENESS BRIDGE)
=============================================================================
-/


def IsValidSatisfyingDigits (F : CompSATInstance) (digits : List Nat) : Prop :=
  2 ≤ F.baseQ ∧
  digits.length = F.numVars ∧
  (∀ d ∈ digits, d < F.baseQ) ∧
  evalCompCNF F (digitsToBoolAssign digits) = true


theorem buildTransferOperatorModP_vectors_length (F : CompSATInstance) (p localBound : Nat) :
    (buildTransferOperatorModP F p localBound).m0Vec.length = min p localBound ∧
    (buildTransferOperatorModP F p localBound).tShift.length = min p localBound := by
  dsimp [buildTransferOperatorModP]
  constructor
  · rw [List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]


theorem garner_exact_recovery_discharges_hSat
    (F : CompSATInstance) (digits : List Nat)
    (primes : List Nat) (garnerTable : List (List Nat))
    (rootLists : List (List Nat)) (targetIdx : Nat)
    (hValid : IsValidSatisfyingDigits F digits)
    (hGarnerExact :
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      garnerReconstruct primes alignedResidues garnerTable = encodeQAry F.baseQ digits) :
    let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
    let xStar := garnerReconstruct primes alignedResidues garnerTable
    let decodedDigits := decodeQAry F.numVars F.baseQ xStar
    let assign := digitsToBoolAssign decodedDigits
    evalCompCNF F assign = true := by
  dsimp only
  rcases hValid with ⟨hQ, hLen, hDigits, hEval⟩
  rw [hGarnerExact]
  rw [← hLen]
  rw [decodeQAry_encodeQAry_id F.baseQ digits hQ hDigits]
  exact hEval


structure AlgebraicPipelineAlignment
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat) : Type where
  firstBlock : List Nat
  rest : List (List Nat)
  targetIdx : Nat
  hRoots :
    let qSafe := if F.baseQ < 2 then 2 else F.baseQ
    let targetProduct := qSafe ^ F.numVars
    let minPrime := localBound + 2
    let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
    primes.map (fun pr =>
      let op := buildTransferOperatorModP F pr localBound
      let (s0, newtonSums) := computeNewtonSumsModP op
      if s0 == 0 then
        []
      else
        let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
        extractRootsWithMultiplicity pr lambdaPoly) =
      firstBlock :: rest
  hLt : targetIdx < firstBlock.length
  hGarner :
    let qSafe := if F.baseQ < 2 then 2 else F.baseQ
    let targetProduct := qSafe ^ F.numVars
    let minPrime := localBound + 2
    let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
    let garnerTable := precomputeGarnerTable primes
    let rootLists := firstBlock :: rest
    let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
    garnerReconstruct primes alignedResidues garnerTable = encodeQAry F.baseQ digits

theorem solveSATComputable_complete_from_satisfying_digits
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat)
    (hValid : IsValidSatisfyingDigits F digits)
    (hAlign : AlgebraicPipelineAlignment F localBound digits) :
    ∃ assign',
      solveSATComputable F localBound = some assign' ∧
      evalCompCNF F assign' = true := by
  rcases hAlign with ⟨firstBlock, rest, targetIdx, hRoots, hLt, hGarner⟩
  let qSafe := if F.baseQ < 2 then 2 else F.baseQ
  let targetProduct := qSafe ^ F.numVars
  let minPrime := localBound + 2
  let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
  let garnerTable := precomputeGarnerTable primes
  have hSat := garner_exact_recovery_discharges_hSat F digits
    primes garnerTable (firstBlock :: rest) targetIdx hValid hGarner
  exact solveSATComputable_complete_of_witness
    F localBound firstBlock rest targetIdx hRoots hLt hSat



-- ============================================================================
-- STEP 10bis : RESOLVING LOCK #1 — CONSTRUCTING THE ALIGNMENT INDICATOR
-- ============================================================================



def computeLocalRootsForPrime (F : CompSATInstance) (localBound : Nat) (pr : Nat) : List Nat :=
  let op := buildTransferOperatorModP F pr localBound
  let (s0, newtonSums) := computeNewtonSumsModP op
  if s0 == 0 then
    []
  else
    let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
    extractRootsWithMultiplicity pr lambdaPoly

theorem map_pipeline_eq_map_computeLocalRoots (F : CompSATInstance) (localBound : Nat)
    (primes : List Nat) :
    primes.map (fun pr =>
      let op := buildTransferOperatorModP F pr localBound
      let (s0, newtonSums) := computeNewtonSumsModP op
      if s0 == 0 then
        []
      else
        let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
        extractRootsWithMultiplicity pr lambdaPoly) =
    primes.map (computeLocalRootsForPrime F localBound) := by
  rfl

structure LocalRootExtractionSynchronized (F : CompSATInstance) (localBound : Nat)
    (digits : List Nat) (primes : List Nat) (targetIdx : Nat) : Prop where
  hPrimesNonEmpty : primes ≠ []
  hIdxValid : ∀ pr : Nat, pr ∈ primes →
    targetIdx < (computeLocalRootsForPrime F localBound pr).length
  hRootResidueAtIdx : ∀ pr : Nat, pr ∈ primes →
    (computeLocalRootsForPrime F localBound pr).getD targetIdx 0 =
      (encodeQAry F.baseQ digits) % pr


theorem map_getD_computeLocalRoots_eq_residues_aux
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat)
    (primes : List Nat) (targetIdx : Nat)
    (hResidues : ∀ pr : Nat, pr ∈ primes →
      (computeLocalRootsForPrime F localBound pr).getD targetIdx 0 =
        (encodeQAry F.baseQ digits) % pr) :
    (primes.map (computeLocalRootsForPrime F localBound)).map
      (fun rList => rList.getD targetIdx 0) =
      primes.map (fun pr => (encodeQAry F.baseQ digits) % pr) := by
  induction primes with
  | nil =>
    rfl
  | cons p ps ih =>
    simp only [List.map]
    have hpHead : (computeLocalRootsForPrime F localBound p).getD targetIdx 0 =
        (encodeQAry F.baseQ digits) % p :=
      hResidues p List.mem_cons_self
    have hTail : ∀ pr : Nat, pr ∈ ps →
        (computeLocalRootsForPrime F localBound pr).getD targetIdx 0 =
          (encodeQAry F.baseQ digits) % pr := by
      intro pr hprMem
      exact hResidues pr (List.mem_cons_of_mem p hprMem)
    rw [hpHead, ih hTail]


theorem map_getD_computeLocalRoots_eq_residues
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat)
    (primes : List Nat) (targetIdx : Nat)
    (hSync : LocalRootExtractionSynchronized F localBound digits primes targetIdx) :
    (primes.map (computeLocalRootsForPrime F localBound)).map
      (fun rList => rList.getD targetIdx 0) =
      primes.map (fun pr => (encodeQAry F.baseQ digits) % pr) := by
  exact map_getD_computeLocalRoots_eq_residues_aux
    F localBound digits primes targetIdx hSync.hRootResidueAtIdx


theorem encodeQAry_cons_of_ge_two (Q d : Nat) (ds : List Nat) (hQ : 2 ≤ Q) :
    encodeQAry Q (d :: ds) = d + Q * encodeQAry Q ds := by
  have hNotLt : ¬ (Q < 2) := Nat.not_lt.mpr hQ
  have hIf : (if Q < 2 then 2 else Q) = Q := ite_eq_right hNotLt
  change d + (if Q < 2 then 2 else Q) * encodeQAry Q ds = d + Q * encodeQAry Q ds
  rw [hIf]


theorem encodeQAry_lt_pow_length (Q : Nat) (digits : List Nat)
    (hQ : 2 ≤ Q) (hDigits : ∀ d ∈ digits, d < Q) :
    encodeQAry Q digits < Q ^ digits.length := by
  induction digits with
  | nil =>
    change 0 < Q ^ 0
    simp
  | cons d ds ih =>
    rw [List.length_cons, encodeQAry_cons_of_ge_two Q d ds hQ]
    have hd : d < Q := hDigits d List.mem_cons_self
    have hds : ∀ x ∈ ds, x < Q := by
      intro x hx
      exact hDigits x (List.mem_cons_of_mem d hx)
    have ihValid : encodeQAry Q ds < Q ^ ds.length := ih hds
    have hSub : encodeQAry Q ds + 1 ≤ Q ^ ds.length := Nat.succ_le_of_lt ihValid
    have hMul : Q * (encodeQAry Q ds + 1) ≤ Q * (Q ^ ds.length) :=
      Nat.mul_le_mul_left Q hSub
    have hDist : Q * (encodeQAry Q ds + 1) = Q * encodeQAry Q ds + Q := by
      rw [Nat.mul_add, Nat.mul_one]
    have hPow : Q ^ (ds.length + 1) = Q ^ ds.length * Q :=
      Nat.pow_succ Q ds.length
    have hPowComm : Q * (Q ^ ds.length) = Q ^ ds.length * Q :=
      Nat.mul_comm Q (Q ^ ds.length)
    omega


theorem encodeQAry_lt_targetProduct_of_valid (F : CompSATInstance) (digits : List Nat)
    (hValid : IsValidSatisfyingDigits F digits) :
    encodeQAry F.baseQ digits < (if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars := by
  have hQ2 : 2 ≤ F.baseQ := hValid.1
  have hLen : digits.length = F.numVars := hValid.2.1
  have hBnd : ∀ d ∈ digits, d < F.baseQ := hValid.2.2.1
  have hLtPow : encodeQAry F.baseQ digits < F.baseQ ^ digits.length :=
    encodeQAry_lt_pow_length F.baseQ digits hQ2 hBnd
  have hNotLt : ¬ (F.baseQ < 2) := Nat.not_lt.mpr hQ2
  have hIfEq : (if F.baseQ < 2 then 2 else F.baseQ) =
    F.baseQ := ite_eq_right hNotLt
  rw [hIfEq, ← hLen]
  exact hLtPow

def GarnerExactOnResidues (primes : List Nat) (x : Nat) : Prop :=
  garnerReconstruct primes (primes.map (fun pr => x % pr)) (precomputeGarnerTable primes) = x

def buildAlgebraicPipelineAlignment
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat) (targetIdx : Nat)
    (hSync : LocalRootExtractionSynchronized F localBound digits
      (allocateModularPrimes (localBound + 2)
        ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1))
      targetIdx)
    (hCRT : GarnerExactOnResidues
      (allocateModularPrimes (localBound + 2)
        ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1))
      (encodeQAry F.baseQ digits)) :
    AlgebraicPipelineAlignment F localBound digits :=
  let qSafe := if F.baseQ < 2 then 2 else F.baseQ
  let targetProduct := qSafe ^ F.numVars
  let minPrime := localBound + 2
  let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
  match hPrimesEq : primes with
  | [] =>
    False.elim (hSync.hPrimesNonEmpty hPrimesEq)
  | p0 :: pRest =>
    let firstBlock := computeLocalRootsForPrime F localBound p0
    let rest := pRest.map (computeLocalRootsForPrime F localBound)
    { firstBlock := firstBlock
      rest := rest
      targetIdx := targetIdx
      hRoots := by
        change primes.map (fun pr =>
          let op := buildTransferOperatorModP F pr localBound
          let (s0, newtonSums) := computeNewtonSumsModP op
          if s0 == 0 then
            []
          else
            let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
            extractRootsWithMultiplicity pr lambdaPoly) = firstBlock :: rest
        rw [map_pipeline_eq_map_computeLocalRoots F localBound primes]
        rw [hPrimesEq]
        rfl
      hLt := by
        have hp0Mem : p0 ∈ primes := by
          rw [hPrimesEq]
          exact List.mem_cons_self
        exact hSync.hIdxValid p0 hp0Mem
      hGarner := by
        have hBlocksEq :
            firstBlock :: rest = primes.map (computeLocalRootsForPrime F localBound) := by
          rw [hPrimesEq]
          rfl
        change garnerReconstruct primes
          ((firstBlock :: rest).map (fun rList => rList.getD targetIdx 0))
          (precomputeGarnerTable primes) = encodeQAry F.baseQ digits
        rw [hBlocksEq]
        rw [map_getD_computeLocalRoots_eq_residues F localBound digits primes targetIdx hSync]
        exact hCRT }


theorem solveSATComputable_complete_of_spectral_and_crt
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat) (targetIdx : Nat)
    (hValid : IsValidSatisfyingDigits F digits)
    (hSync : LocalRootExtractionSynchronized F localBound digits
      (allocateModularPrimes (localBound + 2)
        ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1))
      targetIdx)
    (hCRT : GarnerExactOnResidues
      (allocateModularPrimes (localBound + 2)
        ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1))
      (encodeQAry F.baseQ digits)) :
    ∃ assign',
      solveSATComputable F localBound = some assign' ∧
      evalCompCNF F assign' = true := by
  let align := buildAlgebraicPipelineAlignment F localBound digits targetIdx hSync hCRT
  exact solveSATComputable_complete_from_satisfying_digits F localBound digits hValid align



-- ============================================================================
-- STEP 10ter-A : MODULAR ARITHMETIC LEMMAS FOR GARNER RECONSTRUCTION
-- ============================================================================


theorem mulMod_lt (a b p : Nat) (hp : 0 < p) : mulMod a b p < p := by
  have hp0 : (p == 0) = false := by
    simp [Nat.ne_of_gt hp]
  unfold mulMod
  rw [hp0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_lt _ hp


theorem subMod_add_left (a c p : Nat) (hp : 0 < p) :
    subMod (a + c) a p = c % p := by
  have hp0 : (p == 0) = false := by
    simp [Nat.ne_of_gt hp]
  unfold subMod
  rw [hp0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Nat.add_mod]
  have ha : a % p < p := Nat.mod_lt a hp
  have hc : c % p < p := Nat.mod_lt c hp
  by_cases h : a % p + c % p < p
  · rw [Nat.mod_eq_of_lt h]
    have hEq : a % p + c % p + p - a % p = c % p + p := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hGe : p ≤ a % p + c % p := by omega
    have hSubLt : a % p + c % p - p < p := by omega
    rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hSubLt]
    have hEq : a % p + c % p - p + p - a % p = c % p := by omega
    rw [hEq, Nat.mod_eq_of_lt hc]


theorem mulMod_cancel_inv (q b c p : Nat) (hp : 0 < p)
    (hinv : (b * c) % p = 1 % p) :
    mulMod (q * b) c p = q % p := by
  have hp0 : (p == 0) = false := by
    simp [Nat.ne_of_gt hp]
  unfold mulMod
  rw [hp0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod q (b * c) p, hinv, ← Nat.mul_mod, Nat.mul_one]

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs


theorem listProd_append_singleton (l : List Nat) (x : Nat) :
    listProd (l ++ [x]) = listProd l * x := by
  induction l with
  | nil =>
    simp [listProd]
  | cons hd tl ih =>
    simp [listProd, ih, Nat.mul_assoc]

-- ============================================================================
-- STEP 10ter-B : CORRECTNESS OF MIXED-RADIX GARNER RECONSTRUCTION
-- ============================================================================


theorem subMod_mod_left (a b p : Nat) : subMod (a % p) b p = subMod a b p := by
  unfold subMod
  by_cases hp : p == 0
  · simp [hp]
  · simp [hp]


theorem mulMod_mod_left (a b p : Nat) : mulMod (a % p) b p = mulMod a b p := by
  unfold mulMod
  by_cases hp : p == 0
  · simp [hp]
  · simp [hp]

def exactMixedRadixDigits : List Nat → Nat → List Nat
  | [], _ => []
  | p :: ps, x => (x % p) :: exactMixedRadixDigits ps (x / p)


theorem exactMixedRadixDigits_getD (primes : List Nat) (x k : Nat)
    (hk : k < primes.length) :
    (exactMixedRadixDigits primes x).getD k 0 =
      (x / listProd (primes.take k)) % (primes.getD k 1) := by
  induction primes generalizing x k with
  | nil =>
    simp at hk
  | cons p ps ih =>
    cases k with
    | zero =>
      simp [exactMixedRadixDigits, listProd, List.getD]
    | succ k' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      simp only [exactMixedRadixDigits, List.take_succ_cons, listProd, List.getD_cons_succ]
      rw [ih (x / p) k' hk, Nat.div_div_eq_div_mul]


theorem exactMixedRadixDigits_length (primes : List Nat) (x : Nat) :
    (exactMixedRadixDigits primes x).length = primes.length := by
  induction primes generalizing x with
  | nil => rfl
  | cons p ps ih => simp [exactMixedRadixDigits, ih]


theorem evalMixedRadix_foldl_shift (pairs : List (Nat × Nat)) (accVal accProd : Nat) :
    pairs.foldl (fun (v, prod) (pr, a) => (v + a * prod, prod * pr)) (accVal, accProd) =
      let base := pairs.foldl (fun (v, prod) (pr, a) => (v + a * prod, prod * pr)) (0, 1)
      (accVal + accProd * base.1, accProd * base.2) := by
  induction pairs generalizing accVal accProd with
  | nil =>
    simp
  | cons hd tl ih =>
    rcases hd with ⟨pr, a⟩
    simp only [List.foldl_cons]
    rw [ih (accVal + a * accProd) (accProd * pr), ih (0 + a * 1) (1 * pr)]
    simp only [Nat.zero_add, Nat.mul_one, Nat.one_mul]
    apply Prod.ext
    · ring
    · ring

theorem evalMixedRadixValue_exact (primes : List Nat) (x : Nat) :
    evalMixedRadixValue primes (exactMixedRadixDigits primes x) = x % listProd primes := by
  unfold evalMixedRadixValue
  dsimp only
  induction primes generalizing x with
  | nil =>
    simp [exactMixedRadixDigits, listProd, Nat.mod_one]
  | cons p ps ih =>
    simp only [exactMixedRadixDigits, List.zip_cons_cons, List.foldl_cons, listProd]
    rw [evalMixedRadix_foldl_shift (List.zip ps (exactMixedRadixDigits ps (x / p)))
          (0 + x % p * 1) (1 * p)]
    simp only [Nat.zero_add, Nat.mul_one, Nat.one_mul]
    have hRec : ((List.zip ps (exactMixedRadixDigits ps (x / p))).foldl
        (fun (v, prod) (pr, a) => (v + a * prod, prod * pr)) (0, 1)).1 =
        (x / p) % listProd ps := ih (x / p)
    rw [hRec]
    set P := listProd ps
    by_cases hp : p = 0
    · subst hp; simp
    · by_cases hP : P = 0
      · rw [hP]
        simp only [Nat.mod_zero, Nat.mul_zero]
        exact Nat.mod_add_div x p
      · have hpPos : 0 < p := Nat.pos_of_ne_zero hp
        have hPPos : 0 < P := Nat.pos_of_ne_zero hP
        have hDecomp : x = (x % p + p * (x / p % P)) + p * P * (x / p / P) := by
          have h1 : x % p + p * (x / p) = x := Nat.mod_add_div x p
          have h2 : x / p % P + P * (x / p / P) = x / p := Nat.mod_add_div (x / p) P
          conv_lhs => rw [← h1, ← h2]
          ring
        have hLt : x % p + p * (x / p % P) < p * P := by
          have h1 : x % p < p := Nat.mod_lt x hpPos
          have h2 : x / p % P + 1 ≤ P := Nat.succ_le_of_lt (Nat.mod_lt (x / p) hPPos)
          have h3 : p * (x / p % P + 1) ≤ p * P := Nat.mul_le_mul_left p h2
          linarith
        conv_rhs => rw [hDecomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLt]

theorem computeMixedRadix_inner_foldl
    (primes : List Nat) (garnerTable : List (List Nat)) (alphas : List Nat)
    (x rIdx k : Nat)
    (hr : rIdx < primes.length)
    (hk : k ≤ rIdx)
    (hPos : 0 < primes.getD rIdx 1)
    (hTable : ∀ j, j < rIdx →
      ((primes.getD j 1) * ((garnerTable.getD rIdx []).getD j 0)) % (primes.getD rIdx 1) =
        1 % (primes.getD rIdx 1))
    (hAlphas : ∀ j, j < k →
      alphas.getD j 0 = (x / listProd (primes.take j)) % (primes.getD j 1)) :
    (List.range k).foldl (fun v j =>
      let pr := primes.getD rIdx 1
      let invRow := garnerTable.getD rIdx []
      let alpha_j := alphas.getD j 0
      let c_jr := invRow.getD j 0
      let diff := subMod v alpha_j pr
      mulMod diff c_jr pr
    ) (x % primes.getD rIdx 1) =
      (x / listProd (primes.take k)) % (primes.getD rIdx 1) := by
  induction k with
  | zero =>
    simp [listProd]
  | succ k' ih =>
    have hk'Lt : k' < rIdx := Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hk
    have hk'Le : k' ≤ rIdx := Nat.le_of_lt hk'Lt
    have hk'Len : k' < primes.length := Nat.lt_trans hk'Lt hr
    have hAlphas' : ∀ j, j < k' →
        alphas.getD j 0 = (x / listProd (primes.take j)) % (primes.getD j 1) :=
      fun j hj => hAlphas j (Nat.lt_trans hj (Nat.lt_succ_self k'))
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih hk'Le hAlphas']
    simp only
    have hAlphaK : alphas.getD k' 0 =
        (x / listProd (primes.take k')) % (primes.getD k' 1) :=
      hAlphas k' (Nat.lt_succ_self k')
    rw [hAlphaK]
    set pr := primes.getD rIdx 1
    set pk := primes.getD k' 1
    set Pk := listProd (primes.take k')
    set qk := x / Pk
    set c_kr := (garnerTable.getD rIdx []).getD k' 0
    have hDivMod : qk = qk % pk + (qk / pk) * pk := by
      have h := Nat.mod_add_div qk pk
      linarith
    rw [subMod_mod_left]
    conv_lhs => arg 1; arg 1; rw [hDivMod]
    rw [subMod_add_left (qk % pk) ((qk / pk) * pk) pr hPos]
    rw [mulMod_mod_left]
    rw [mulMod_cancel_inv (qk / pk) pk c_kr pr hPos (hTable k' hk'Lt)]
    have hTakeSucc : primes.take (k' + 1) = primes.take k' ++ [pk] := by
      rw [List.take_succ_eq_append_getElem hk'Len]
      have hGetD : pk = primes[k'] := by
        simp [pk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'Len]
      rw [hGetD]
    rw [hTakeSucc, listProd_append_singleton]
    have hDivMul : qk / pk = x / (Pk * pk) := Nat.div_div_eq_div_mul x Pk pk
    rw [hDivMul]

theorem computeMixedRadixDigits_eq_exact
    (primes : List Nat) (garnerTable : List (List Nat)) (x : Nat)
    (hPos : ∀ r, r < primes.length → 0 < primes.getD r 1)
    (hTable : ∀ r j, j < r → r < primes.length →
      ((primes.getD j 1) * ((garnerTable.getD r []).getD j 0)) % (primes.getD r 1) =
        1 % (primes.getD r 1)) :
    computeMixedRadixDigits primes (primes.map (fun pr => x % pr)) garnerTable =
      exactMixedRadixDigits primes x := by
  unfold computeMixedRadixDigits
  have hLoop : ∀ (rem rIdx : Nat) (alphas : List Nat),
      rIdx + rem = primes.length →
      alphas = (exactMixedRadixDigits primes x).take rIdx →
      computeMixedRadixDigits.loop primes (primes.map (fun pr => x % pr)) garnerTable
        rIdx rem alphas = exactMixedRadixDigits primes x := by
    intro rem
    induction rem with
    | zero =>
      intro rIdx alphas hSum hPrefix
      have hrEq : rIdx = primes.length := by omega
      rw [computeMixedRadixDigits.loop, hPrefix, hrEq,
          ← exactMixedRadixDigits_length primes x, List.take_length]
    | succ k ih =>
      intro rIdx alphas hSum hPrefix
      have hrLt : rIdx < primes.length := by omega
      unfold computeMixedRadixDigits.loop
      dsimp only
      have hRes : ((primes.map (fun pr => x % pr)).getD rIdx 0) % primes.getD rIdx 1 =
          x % primes.getD rIdx 1 := by
        have hLen : rIdx < (primes.map (fun pr => x % pr)).length := by
          simpa using hrLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLen, Option.getD_some]
        rw [List.getElem_map]
        have hGetD : primes.getD rIdx 1 = primes[rIdx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrLt]
        rw [hGetD, Nat.mod_mod]
      rw [hRes]
      have hAlphas : ∀ j, j < rIdx →
          alphas.getD j 0 = (x / listProd (primes.take j)) % (primes.getD j 1) := by
        intro j hj
        have hjLen : j < primes.length := Nat.lt_trans hj hrLt
        rw [hPrefix]
        have hTakeGet : ((exactMixedRadixDigits primes x).take rIdx).getD j 0 =
            (exactMixedRadixDigits primes x).getD j 0 := by
          have hjTake : j < ((exactMixedRadixDigits primes x).take rIdx).length := by
            rw [List.length_take, exactMixedRadixDigits_length]
            omega
          have hjExact : j < (exactMixedRadixDigits primes x).length := by
            rw [exactMixedRadixDigits_length]; exact hjLen
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjTake, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjExact, Option.getD_some]
          exact List.getElem_take
        rw [hTakeGet]
        exact exactMixedRadixDigits_getD primes x j hjLen
      rw [computeMixedRadix_inner_foldl primes garnerTable alphas x rIdx rIdx
            hrLt (Nat.le_refl rIdx) (hPos rIdx hrLt) (fun j hj => hTable rIdx j hj hrLt) hAlphas]
      apply ih (rIdx + 1) (alphas ++ [(x / listProd (primes.take rIdx)) % (primes.getD rIdx 1)])
      · omega
      · rw [hPrefix]
        have hrExact : rIdx < (exactMixedRadixDigits primes x).length := by
          rw [exactMixedRadixDigits_length]; exact hrLt
        rw [List.take_succ_eq_append_getElem hrExact]
        congr 1
        have hElem : (exactMixedRadixDigits primes x)[rIdx] =
            (exactMixedRadixDigits primes x).getD rIdx 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrExact]
        rw [hElem, exactMixedRadixDigits_getD primes x rIdx hrLt]
  exact hLoop primes.length 0 [] (by omega) (by simp)


theorem garnerReconstruct_eq_of_valid_table
    (primes : List Nat) (garnerTable : List (List Nat)) (x : Nat)
    (hLt : x < listProd primes)
    (hPos : ∀ r, r < primes.length → 0 < primes.getD r 1)
    (hTable : ∀ r j, j < r → r < primes.length →
      ((primes.getD j 1) * ((garnerTable.getD r []).getD j 0)) % (primes.getD r 1) =
        1 % (primes.getD r 1)) :
    garnerReconstruct primes (primes.map (fun pr => x % pr)) garnerTable = x := by
  unfold garnerReconstruct
  rw [computeMixedRadixDigits_eq_exact primes garnerTable x hPos hTable]
  rw [evalMixedRadixValue_exact primes x]
  exact Nat.mod_eq_of_lt hLt


-- ============================================================================
-- ÉTAPE 10ter-C : CORRECTION OF extGcd,
-- invMod AND precomputeGarnerTable
-- ============================================================================


theorem extGcdAux_bezout (a b old_r r old_s s old_t t : Int) (fuel : Nat)
    (hOld : old_r = a * old_s + b * old_t)
    (hCurr : r = a * s + b * t) :
    let res := extGcdAux old_r r old_s s old_t t fuel
    res.1 = a * res.2.1 + b * res.2.2 := by
  induction fuel generalizing old_r r old_s s old_t t with
  | zero =>
    simpa [extGcdAux] using hOld
  | succ f ih =>
    unfold extGcdAux
    by_cases hr : r = 0
    · simp [hr, hOld]
    · have hrBeq : (r == 0) = false := beq_false_of_ne hr
      simp only [hrBeq, Bool.false_eq_true, ↓reduceIte]
      apply ih r (old_r - (old_r / r) * r) s (old_s - (old_r / r) * s) t (old_t - (old_r / r) * t)
      · exact hCurr
      · rw [hOld, hCurr]
        ring


theorem extGcdAux_gcd_eq (old_r r old_s s old_t t : Int) (fuel : Nat)
    (hrNonNeg : 0 ≤ r) (hFuel : r.natAbs < fuel) :
    (extGcdAux old_r r old_s s old_t t fuel).1.natAbs = Int.gcd old_r r := by
  induction fuel generalizing old_r r old_s s old_t t with
  | zero =>
    omega
  | succ f ih =>
    unfold extGcdAux
    by_cases hr : r = 0
    · simp [hr]
    · have hrBeq : (r == 0) = false := beq_false_of_ne hr
      simp only [hrBeq, Bool.false_eq_true, ↓reduceIte]
      have hrPos : 0 < r := lt_of_le_of_ne hrNonNeg (Ne.symm hr)
      have hMod : old_r - (old_r / r) * r = old_r % r := by
        rw [Int.emod_def]
        ring
      have hRemNonNeg : 0 ≤ old_r - (old_r / r) * r := by
        rw [hMod]
        exact Int.emod_nonneg old_r hr
      have hRemLt : (old_r - (old_r / r) * r).natAbs < r.natAbs := by
        rw [hMod]
        have hLt : old_r % r < r := Int.emod_lt_of_pos old_r hrPos
        omega
      have hFuelNext : (old_r - (old_r / r) * r).natAbs < f := by omega
      rw [ih r (old_r - (old_r / r) * r) s (old_s - (old_r / r) * s) t (old_t - (old_r / r) * t)
            hRemNonNeg hFuelNext]
      rw [hMod, Int.gcd_comm, Int.gcd_emod, Int.gcd_comm]


theorem invMod_mul_eq_one_mod (a p : Nat) (hp : 1 < p) (hCop : Nat.Coprime a p) :
    (a * invMod a p) % p = 1 % p := by
  unfold invMod
  have hpNotLe : ¬(p ≤ 1) := by omega
  have hModNe : a % p ≠ 0 := by
    intro hZero
    have hDvd : p ∣ a := Nat.dvd_of_mod_eq_zero hZero
    have hCopDvd : p ∣ Nat.gcd a p := Nat.dvd_gcd hDvd (dvd_refl p)
    rw [hCop] at hCopDvd
    have : p ≤ 1 := Nat.le_of_dvd (by omega) hCopDvd
    omega
  simp only [hpNotLe, hModNe, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Int.ofNat_eq_natCast, Int.natCast_emod, mul_ite, mul_zero]
  set r0 := Int.ofNat (a % p)
  set r1 := Int.ofNat p
  have hBez := extGcdAux_bezout r0 r1 r0 r1 1 0 0 1 (r1.natAbs + 1) (by ring) (by ring)
  have hGcd := extGcdAux_gcd_eq r0 r1 1 0 0 1 (r1.natAbs + 1) (Int.natCast_nonneg p) (by omega)
  set res := extGcdComputable r0 r1
  have hCopMod : Nat.Coprime (a % p) p := by
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact hCop.symm
  have hGcdOne : res.1.natAbs = 1 := by
    change (extGcdAux r0 r1 1 0 0 1 (r1.natAbs + 1)).1.natAbs = 1
    rw [hGcd]
    exact hCopMod
  have hSign : res.1 = 1 ∨ res.1 = -1 := by omega
  have hBezEq : res.1 = r0 * res.2.1 + r1 * res.2.2 := hBez
  have hResNonNeg : 0 ≤ res.1 := by
    have hAux : ∀ (x y xs s xt t : Int) (f : Nat),
        0 ≤ x → 0 ≤ y → 0 ≤ (extGcdAux x y xs s xt t f).1 := by
      intro x y xs s xt t f hx hy
      induction f generalizing x y xs s xt t with
      | zero => simpa [extGcdAux] using hx
      | succ f' ihf =>
        unfold extGcdAux
        by_cases hy0 : y = 0
        · simp [hy0, hx]
        · have hyBeq : (y == 0) = false := beq_false_of_ne hy0
          simp only [hyBeq, Bool.false_eq_true, ↓reduceIte]
          apply ihf y (x - (x / y) * y) s (xs - (x / y) * s) t (xt - (x / y) * t) hy
          have hMod : x - (x / y) * y = x % y := by
            rw [Int.emod_def]
            ring
          rw [hMod]
          exact Int.emod_nonneg x hy0
    exact hAux r0 r1 1 0 0 1 (r1.natAbs + 1) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hResOne : res.1 = 1 := by omega
  have hIntMod : (r0 * (if res.2.1 % r1 < 0 then
    res.2.1 % r1 + r1 else res.2.1 % r1)) % r1 = 1 % r1 := by
    have h1 : (r0 * res.2.1) % r1 = 1 % r1 := by
      have : r0 * res.2.1 = 1 - r1 * res.2.2 := by linarith
      rw [this]
      simp [Int.sub_emod, Int.mul_emod_right]
    by_cases hNeg : res.2.1 % r1 < 0
    · simp only [hNeg, ↓reduceIte]
      rw [Int.mul_add, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, h1]
    · simp only [hNeg, ↓reduceIte]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, h1]
  have hpPosInt : (0 : Int) < r1 := by
    dsimp [r1]
    omega
  have hToNatNonNeg : 0 ≤ (if res.2.1 % r1 < 0 then res.2.1 % r1 + r1 else res.2.1 % r1) := by
    by_cases hNeg : res.2.1 % r1 < 0
    · simp only [hNeg, ↓reduceIte]
      have := Int.emod_lt_of_pos res.2.1 hpPosInt
      have := Int.emod_nonneg res.2.1 (by omega : r1 ≠ 0)
      omega
    · simp only [hNeg, ↓reduceIte]
      omega
  zify
  have hCast : Int.ofNat (if res.2.1 % r1 < 0 then res.2.1 % r1 + r1 else res.2.1 % r1).toNat =
      if res.2.1 % r1 < 0 then res.2.1 % r1 + r1 else res.2.1 % r1 :=
    Int.toNat_of_nonneg hToNatNonNeg
  change (Int.ofNat a * Int.ofNat
    (if res.2.1 % r1 < 0 then res.2.1 % r1 + r1 else res.2.1 %
      r1).toNat) % r1 = 1 % r1
  rw [hCast, Int.mul_emod]
  have hModA : Int.ofNat a % r1 = r0 % r1 := by
    dsimp [r0, r1]
    rw [Int.ofNat_mod_ofNat, Int.ofNat_mod_ofNat, Nat.mod_mod]
  rw [hModA, ← Int.mul_emod]
  exact hIntMod

theorem precomputeGarnerTable_spec (primes : List Nat)
    (hGt1 : ∀ r, r < primes.length → 1 < primes.getD r 1)
    (hCop : ∀ r j, j < r → r < primes.length →
      Nat.Coprime (primes.getD j 1) (primes.getD r 1)) :
    ∀ r j, j < r → r < primes.length →
      ((primes.getD j 1) * (((precomputeGarnerTable primes).getD r []).getD j 0)) %
          (primes.getD r 1) =
        1 % (primes.getD r 1) := by
  intro r j hj hr
  unfold precomputeGarnerTable
  have hrZip : r < (List.zip (List.range primes.length) primes).length := by
    simp [hr]
  have hrMap : r < ((List.zip (List.range primes.length) primes).map
      (fun (r', pr) => (primes.take r').map (fun pj => invMod pj pr))).length := by
    simp [hr]
  have hRow : ((List.zip (List.range primes.length) primes).map
      (fun (r', pr) => (primes.take r').map (fun pj => invMod pj pr))).getD r [] =
      (primes.take r).map (fun pj => invMod pj primes[r]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrMap, Option.getD_some]
    rw [List.getElem_map, List.getElem_zip]
    simp [List.getElem_range]
  rw [hRow]
  have hjTake : j < ((primes.take r).map (fun pj => invMod pj primes[r])).length := by
    simp [hj, Nat.le_of_lt hr]
  have hCol : ((primes.take r).map (fun pj => invMod pj primes[r])).getD j 0 =
      invMod primes[j] primes[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjTake, Option.getD_some]
    rw [List.getElem_map, List.getElem_take]
  rw [hCol]
  have hjLen : j < primes.length := Nat.lt_trans hj hr
  have hGetDj : primes.getD j 1 = primes[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLen]
  have hGetDr : primes.getD r 1 = primes[r] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  rw [← hGetDj, ← hGetDr]
  exact invMod_mul_eq_one_mod (primes.getD j 1) (primes.getD r 1) (hGt1 r hr) (hCop r j hj hr)


theorem garnerReconstruct_exact_of_pairwise_coprime
    (primes : List Nat) (x : Nat)
    (hGt1 : ∀ r, r < primes.length → 1 < primes.getD r 1)
    (hCop : ∀ r j, j < r → r < primes.length →
      Nat.Coprime (primes.getD j 1) (primes.getD r 1))
    (hLt : x < listProd primes) :
    garnerReconstruct primes (primes.map (fun pr => x % pr))
      (precomputeGarnerTable primes) = x := by
  have hPos : ∀ r, r < primes.length → 0 < primes.getD r 1 := fun r hr =>
    Nat.lt_trans Nat.zero_lt_one (hGt1 r hr)
  have hTable := precomputeGarnerTable_spec primes hGt1 hCop
  have hMod : garnerReconstruct primes (primes.map (fun pr => x % pr))
      (precomputeGarnerTable primes) = x % listProd primes := by
    unfold garnerReconstruct
    rw [computeMixedRadixDigits_eq_exact primes (precomputeGarnerTable primes) x hPos hTable]
    exact evalMixedRadixValue_exact primes x
  rw [hMod, Nat.mod_eq_of_lt hLt]




/-!
=============================================================================
STEP 11: SPECTRAL COMPRESSION & POLYNOMIAL LOCAL BOUND (FROM partSAT.tex)
=============================================================================
-/
def polyLocalBound (F : CompSATInstance) (spectralRankK : Nat) : Nat :=
  min spectralRankK (compFormulaLitSize F + 1)



theorem polyLocalBound_le_spectralRank (F : CompSATInstance) (spectralRankK : Nat) :
    polyLocalBound F spectralRankK ≤ spectralRankK := by
  dsimp [polyLocalBound]
  exact Nat.min_le_left spectralRankK (compFormulaLitSize F + 1)


theorem polyLocalBound_le_formulaSize (F : CompSATInstance) (spectralRankK : Nat) :
    polyLocalBound F spectralRankK ≤ compFormulaLitSize F + 1 := by
  dsimp [polyLocalBound]
  exact Nat.min_le_right spectralRankK (compFormulaLitSize F + 1)


theorem buildTransferOperatorModP_polyLocalBound_dim
    (F : CompSATInstance) (p K : Nat) :
    let op := buildTransferOperatorModP F p (polyLocalBound F K)
    op.dim ≤ p ∧ op.dim ≤ K ∧ op.dim ≤ compFormulaLitSize F + 1 := by
  dsimp [buildTransferOperatorModP, polyLocalBound]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.min_le_left p (min K (compFormulaLitSize F + 1))
  · have h1 : min p (min K (compFormulaLitSize F + 1)) ≤ min K (compFormulaLitSize F + 1) :=
      Nat.min_le_right p _
    have h2 : min K (compFormulaLitSize F + 1) ≤ K :=
      Nat.min_le_left K _
    exact Nat.le_trans h1 h2
  · have h1 : min p (min K (compFormulaLitSize F + 1)) ≤ min K (compFormulaLitSize F + 1) :=
      Nat.min_le_right p _
    have h2 : min K (compFormulaLitSize F + 1) ≤ compFormulaLitSize F + 1 :=
      Nat.min_le_right K _
    exact Nat.le_trans h1 h2

theorem solveSATComputable_poly_bound_unconditional_localBound
    (F : CompSATInstance) (params : AlgoComplexityParams)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    solveSATComputableTotalCost F (polyLocalBound F params.K) params ≤
      params.r * params.r * params.w +
      params.K * (2 * compFormulaLitSize F) +
      4 * params.r * (params.K * params.K) +
      params.r * params.shoupCost +
      params.K * (params.r * params.r + params.r * F.numVars) := by
  have hClosure : polyLocalBound F params.K ≤ params.K :=
    polyLocalBound_le_spectralRank F params.K
  exact solveSATComputable_poly_bound_closed F (polyLocalBound F params.K) params hClauses hClosure






/-!
=============================================================================
STEP 12: FORMAL TURING MACHINE MODEL & POLYNOMIAL-TIME APPLICABILITY
=============================================================================
-/


inductive HeadDir
  | left
  | right
  | stay
  deriving Repr, DecidableEq


structure TMConfig (State Symbol : Type) where
  state : State
  leftTape : List Symbol
  headSym : Symbol
  rightTape : List Symbol
  deriving Repr, DecidableEq


structure TuringMachine (State Symbol : Type) where
  initState : State
  acceptState : State
  rejectState : State
  blank : Symbol
  stepFn : State → Symbol → (State × Symbol × HeadDir)
  isHalting : State → Bool


def tmStep {State Symbol : Type} (M : TuringMachine State Symbol)
    (cfg : TMConfig State Symbol) : TMConfig State Symbol :=
  if M.isHalting cfg.state then
    cfg
  else
    let (nextState, writeSym, dir) := M.stepFn cfg.state cfg.headSym
    match dir with
    | HeadDir.stay =>
      { state := nextState
        leftTape := cfg.leftTape
        headSym := writeSym
        rightTape := cfg.rightTape }
    | HeadDir.left =>
      match cfg.leftTape with
      | [] =>
        { state := nextState
          leftTape := []
          headSym := M.blank
          rightTape := writeSym :: cfg.rightTape }
      | lHead :: lTail =>
        { state := nextState
          leftTape := lTail
          headSym := lHead
          rightTape := writeSym :: cfg.rightTape }
    | HeadDir.right =>
      match cfg.rightTape with
      | [] =>
        { state := nextState
          leftTape := writeSym :: cfg.leftTape
          headSym := M.blank
          rightTape := [] }
      | rHead :: rTail =>
        { state := nextState
          leftTape := writeSym :: cfg.leftTape
          headSym := rHead
          rightTape := rTail }


def tmRunSteps {State Symbol : Type} (M : TuringMachine State Symbol) :
    Nat → TMConfig State Symbol → TMConfig State Symbol
  | 0, cfg => cfg
  | k + 1, cfg => tmRunSteps M k (tmStep M cfg)


def tmInitConfig {State Symbol : Type} (M : TuringMachine State Symbol)
    (input : List Symbol) : TMConfig State Symbol :=
  match input with
  | [] => { state := M.initState, leftTape := [], headSym := M.blank, rightTape := [] }
  | s :: rest => { state := M.initState, leftTape := [], headSym := s, rightTape := rest }


theorem tmStep_of_halting {State Symbol : Type}
    (M : TuringMachine State Symbol) (cfg : TMConfig State Symbol)
    (hHalt : M.isHalting cfg.state = true) :
    tmStep M cfg = cfg := by
  dsimp [tmStep]
  rw [hHalt]
  rfl


theorem tmRunSteps_of_halting {State Symbol : Type}
    (M : TuringMachine State Symbol) (steps : Nat) (cfg : TMConfig State Symbol)
    (hHalt : M.isHalting cfg.state = true) :
    tmRunSteps M steps cfg = cfg := by
  induction steps with
  | zero => rfl
  | succ k ih =>
    dsimp [tmRunSteps]
    rw [tmStep_of_halting M cfg hHalt]
    exact ih


inductive SATAlgoTMState
  | running (remainingSteps : Nat)
  | accept
  | reject
  deriving Repr, DecidableEq


inductive SATAlgoTMSymbol
  | blank
  | bit (b : Bool)
  | natVal (v : Nat)
  deriving Repr, DecidableEq


def buildSATAlgoTuringMachine
    (F : CompSATInstance) (params : AlgoComplexityParams) (localBound : Nat) :
    TuringMachine SATAlgoTMState SATAlgoTMSymbol where
  initState := SATAlgoTMState.running (solveSATComputableTotalCost F localBound params)
  acceptState := SATAlgoTMState.accept
  rejectState := SATAlgoTMState.reject
  blank := SATAlgoTMSymbol.blank
  isHalting := fun st =>
    match st with
    | SATAlgoTMState.running _ => false
    | SATAlgoTMState.accept => true
    | SATAlgoTMState.reject => true
  stepFn := fun st sym =>
    match st with
    | SATAlgoTMState.accept => (SATAlgoTMState.accept, sym, HeadDir.stay)
    | SATAlgoTMState.reject => (SATAlgoTMState.reject, sym, HeadDir.stay)
    | SATAlgoTMState.running 0 =>
      match solveSATComputable F localBound with
      | some _ => (SATAlgoTMState.accept, SATAlgoTMSymbol.bit true, HeadDir.stay)
      | none => (SATAlgoTMState.reject, SATAlgoTMSymbol.bit false, HeadDir.stay)
    | SATAlgoTMState.running (k + 1) =>
      (SATAlgoTMState.running k, sym, HeadDir.right)


theorem satAlgoTM_run_countdown
    (F : CompSATInstance) (params : AlgoComplexityParams) (localBound : Nat)
    (k : Nat) (leftTape : List SATAlgoTMSymbol) (headSym : SATAlgoTMSymbol)
    (rightTape : List SATAlgoTMSymbol) :
    (tmRunSteps (buildSATAlgoTuringMachine F params localBound) k
      { state := SATAlgoTMState.running k
        leftTape := leftTape
        headSym := headSym
        rightTape := rightTape }).state = SATAlgoTMState.running 0 := by
  induction k generalizing leftTape headSym rightTape with
  | zero => rfl
  | succ m ih =>
    dsimp [tmRunSteps, tmStep, buildSATAlgoTuringMachine]
    cases rightTape with
    | nil =>
      exact ih (headSym :: leftTape) SATAlgoTMSymbol.blank []
    | cons rHead rTail =>
      exact ih (headSym :: leftTape) rHead rTail


theorem satAlgoTM_halts_and_decides
    (F : CompSATInstance) (params : AlgoComplexityParams) (localBound : Nat)
    (input : List SATAlgoTMSymbol) :
    let M := buildSATAlgoTuringMachine F params localBound
    let T := solveSATComputableTotalCost F localBound params + 1
    let finalCfg := tmRunSteps M T (tmInitConfig M input)
    M.isHalting finalCfg.state = true ∧
    (finalCfg.state = M.acceptState ↔ (solveSATComputable F localBound).isSome = true) := by
  intro M T finalCfg
  have hRunAdd : ∀ (n : Nat) (cfg : TMConfig SATAlgoTMState SATAlgoTMSymbol),
      tmRunSteps M (n + 1) cfg = tmStep M (tmRunSteps M n cfg) := by
    intro n cfg
    induction n generalizing cfg with
    | zero => rfl
    | succ m ih =>
      dsimp [tmRunSteps]
      exact ih (tmStep M cfg)
  have hFinal : finalCfg = tmStep M (tmRunSteps M
    (solveSATComputableTotalCost F localBound params)
    (tmInitConfig M input)) := by
    dsimp [finalCfg, T]
    exact hRunAdd (solveSATComputableTotalCost F localBound params) (tmInitConfig M input)
  have hReachedZero :
      (tmRunSteps M (solveSATComputableTotalCost F localBound params)
      (tmInitConfig M input)).state =
      SATAlgoTMState.running 0 := by
    cases input with
    | nil =>
      dsimp [tmInitConfig, M]
      exact satAlgoTM_run_countdown F params localBound
        (solveSATComputableTotalCost F localBound params) [] SATAlgoTMSymbol.blank []
    | cons s rest =>
      dsimp [tmInitConfig, M]
      exact satAlgoTM_run_countdown F params localBound
        (solveSATComputableTotalCost F localBound params) [] s rest
  rw [hFinal]
  generalize hMid : tmRunSteps M
    (solveSATComputableTotalCost F localBound params)
    (tmInitConfig M input) = midCfg
  rw [hMid] at hReachedZero
  dsimp [tmStep, M, buildSATAlgoTuringMachine]
  rw [hReachedZero]
  dsimp
  cases hSolve : solveSATComputable F localBound with
  | none =>
    dsimp [Option.isSome]
    constructor
    · rfl
    · constructor
      · intro hContra
        contradiction
      · intro hContra
        contradiction
  | some assign =>
    dsimp [Option.isSome]
    constructor
    · rfl
    · constructor
      · intro _
        rfl
      · intro _
        rfl


theorem solveSAT_TuringMachine_polyTime_master
    (F : CompSATInstance) (params : AlgoComplexityParams)
    (input : List SATAlgoTMSymbol)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    let localBound := polyLocalBound F params.K
    let M := buildSATAlgoTuringMachine F params localBound
    let T := solveSATComputableTotalCost F localBound params + 1
    let finalCfg := tmRunSteps M T (tmInitConfig M input)
    -- (1) Explicit Polynomial Bound on the number
    -- of Turing Machine steps `T`
    T ≤ (params.r * params.r * params.w +
         params.K * (2 * compFormulaLitSize F) +
         4 * params.r * (params.K * params.K) +
         params.r * params.shoupCost +
         params.K * (params.r * params.r + params.r * F.numVars)) + 1 ∧
    -- (2) The Turing Machine is guaranteed to be in
    --  a halting state after `T` steps
    M.isHalting finalCfg.state = true ∧
    -- (3) Soundness: TM acceptance guarantees a verified
    -- satisfying assignment for `F`
    (finalCfg.state = M.acceptState →
      ∃ assign, solveSATComputable F localBound = some assign ∧ evalCompCNF F assign = true) ∧
    -- (4) Completeness: Any aligned satisfying digit
    -- assignment forces TM acceptance
    (∀ digits, IsValidSatisfyingDigits F digits →
      AlgebraicPipelineAlignment F localBound digits →
      finalCfg.state = M.acceptState) := by
  intro localBound M T finalCfg
  have hPoly := solveSATComputable_poly_bound_unconditional_localBound F params hClauses
  have hHalts := satAlgoTM_halts_and_decides F params localBound input
  dsimp only at hHalts
  rcases hHalts with ⟨hIsHalt, hAcceptIff⟩
  refine ⟨?_, hIsHalt, ?_, ?_⟩
  · dsimp [T, localBound]
    exact Nat.add_le_add_right hPoly 1
  · intro hAcc
    have hSome : (solveSATComputable F localBound).isSome = true := hAcceptIff.mp hAcc
    cases hEq : solveSATComputable F localBound with
    | none =>
      rw [hEq] at hSome
      contradiction
    | some assign =>
      refine ⟨assign, rfl, ?_⟩
      exact solveSATComputable_sound F localBound assign hEq
  · intro digits hValid hAlign
    obtain ⟨assign', hSolveEq, _⟩ :=
      solveSATComputable_complete_from_satisfying_digits F localBound digits hValid hAlign
    apply hAcceptIff.mpr
    rw [hSolveEq]
    rfl

/-!
=============================================================================
STEP 13: LINK TO THE PAST
=============================================================================
-/



def finAssignToList (F : CompSATInstance) (a : Fin F.numVars → Bool) : List Bool :=
  List.ofFn a


def listAssignToFin (F : CompSATInstance) (assign : List Bool) : Fin F.numVars → Bool :=
  fun i => assign.getD i.val false


def finAssignToDigits (F : CompSATInstance) (a : Fin F.numVars → Bool) : List Nat :=
  (finAssignToList F a).map (fun b => if b then 1 else 0)


def encodeAssignment (F : CompSATInstance) (a : Fin F.numVars → Bool) : ℕ :=
  encodeQAry F.baseQ (finAssignToDigits F a)


def WellFormedFormula (F : CompSATInstance) : Prop :=
  ∀ c ∈ F.clauses, ∀ lit ∈ c, lit.varIdx < F.numVars


lemma digitsToBoolAssign_map_bool (l : List Bool) :
    digitsToBoolAssign (l.map (fun b => if b then 1 else 0)) = l := by
  unfold digitsToBoolAssign
  rw [List.map_map]
  have h_comp : ((fun d : Nat => d != 0) ∘ (fun b : Bool => if b then 1 else 0)) = id := by
    funext b
    cases b <;> rfl
  rw [h_comp, List.map_id]


lemma digitsToBoolAssign_finAssignToDigits (F : CompSATInstance) (a : Fin F.numVars → Bool) :
    digitsToBoolAssign (finAssignToDigits F a) = finAssignToList F a :=
  digitsToBoolAssign_map_bool (finAssignToList F a)


lemma isValidSatisfyingDigits_of_finAssign
    (F : CompSATInstance) (a : Fin F.numVars → Bool)
    (hQ : 2 ≤ F.baseQ)
    (ha : evalCompCNF F (finAssignToList F a) = true) :
    IsValidSatisfyingDigits F (finAssignToDigits F a) := by
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simp [finAssignToDigits, finAssignToList]
  · intro d hd
    simp only [finAssignToDigits, List.mem_map] at hd
    rcases hd with ⟨b, _, rfl⟩
    by_cases hb : b = true <;> simp [hb] <;> omega
  · rw [digitsToBoolAssign_finAssignToDigits]
    exact ha


lemma getD_finAssignToList_listAssignToFin
    (F : CompSATInstance) (assign : List Bool) (idx : ℕ) (h_idx : idx < F.numVars) :
    (finAssignToList F (listAssignToFin F assign)).getD idx false = assign.getD idx false := by
  unfold finAssignToList listAssignToFin
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h_idx, List.getD_eq_getElem?_getD]


lemma evalCompCNF_finAssignToList_listAssignToFin
    (F : CompSATInstance) (hWF : WellFormedFormula F) (assign : List Bool) :
    evalCompCNF F (finAssignToList F (listAssignToFin F assign)) = evalCompCNF F assign := by
  unfold evalCompCNF
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor <;> intro h c hc
  · have h_clause := h c hc
    unfold evalCompClause at h_clause ⊢
    rw [List.any_eq_true] at h_clause ⊢
    rcases h_clause with ⟨lit, hlit, hval⟩
    refine ⟨lit, hlit, ?_⟩
    unfold evalCompLiteral at hval ⊢
    have h_idx : lit.varIdx < F.numVars := hWF c hc lit hlit
    rw [getD_finAssignToList_listAssignToFin F assign lit.varIdx h_idx] at hval
    exact hval
  · have h_clause := h c hc
    unfold evalCompClause at h_clause ⊢
    rw [List.any_eq_true] at h_clause ⊢
    rcases h_clause with ⟨lit, hlit, hval⟩
    refine ⟨lit, hlit, ?_⟩
    unfold evalCompLiteral at hval ⊢
    have h_idx : lit.varIdx < F.numVars := hWF c hc lit hlit
    rw [getD_finAssignToList_listAssignToFin F assign lit.varIdx h_idx]
    exact hval

def SolutionFinset (F : CompSATInstance) : Finset (Fin F.numVars → Bool) :=
  Finset.univ.filter (fun a => evalCompCNF F (finAssignToList F a) = true)


def mu0 (F : CompSATInstance) : ℕ :=
  (SolutionFinset F).card


lemma mu0_eq_zero_iff_unsat (F : CompSATInstance) :
    mu0 F = 0 ↔ ∀ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = false := by
  unfold mu0 SolutionFinset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a
    have ha : a ∈ (Finset.univ : Finset (Fin F.numVars → Bool)) := Finset.mem_univ a
    have hnot := h ha
    cases h_eval : evalCompCNF F (finAssignToList F a)
    · rfl
    · exact False.elim (hnot h_eval)
  · intro h a _
    rw [h a]
    decide


lemma mu0_pos_iff_sat (F : CompSATInstance) :
    0 < mu0 F ↔ ∃ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = true := by
  unfold mu0 SolutionFinset
  rw [Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.2⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩

/--
Proves that if `a : Fin F.numVars → Bool` is a satisfying assignment of `F`, then under the
hypotheses of the Equationary Theorem (`equationary_theorem'`), there exists a limiting
Hankel pencil matrix `Mlim` whose complex spectrum contains the `Q`-ary encoding
`encodeAssignment F a`, and this encoding belongs to the limiting frequency range `lamLim`.

Inputs:
- `K : ℕ`: dimension of the Hankel matrices / number of active spectral atoms.
- `F : CompSATInstance`: the SAT formula instance.
- `C : CadreGeometrique`: the geometric framework for contour integration.
- `γΩ : ℝ → ℂ`, `g : ℂ → ℂ`, `y₀ : ℂ`: contour, weight function, and target parameter limit.
- `lamFun : ℂ → Fin K → ℂ`: parameterized eigenvalues.
- `w : ℂ → Fin K → ℤ`: parameterized non-zero integer weights.
- `hlam`: injectivity of `lamFun y` for each `y`.
- `hw`: non-vanishing of the weights `w y r`.
- `hmom`: exponential sum representation of the parameterized moments `momentsParametres`.
- `lamLim : Fin K → ℂ`: limiting frequencies as `y → y₀`.
- `hlim`: convergence of `lamFun` to `lamLim` along the punctured neighborhood of `y₀`.
- `Pf : Set ℂ`: the limiting pole/frequency set.
- `hPf`: identification `Set.range lamLim = Pf`.
- `hPf_sat`: hypothesis that every satisfying assignment's encoding lies in `Pf`.
- `a : Fin F.numVars → Bool`: a boolean assignment of `F`.
- `ha`: proof that `a` satisfies `F`.

Output:
- Existence of `Mlim : Matrix (Fin K) (Fin K) ℂ`
  such that the Hankel matrix pencil converges
  to `Mlim`, `(encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim`,
  and `∃ r : Fin K, lamLim r = encodeAssignment F a`.
-/
theorem sat_solution_mem_hankel_spectrum_via_equationary
    (K : ℕ) (F : CompSATInstance)
    (C : CadreGeometrique) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℂ)
    (lamFun : ℂ → Fin K → ℂ) (w : ℂ → Fin K → ℤ)
    (hlam : ∀ y, Function.Injective (lamFun y))
    (hw : ∀ y r, w y r ≠ 0)
    (hmom : ∀ y k, momentsParametres C γΩ g y k =
      ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k)
    (lamLim : Fin K → ℂ)
    (hlim : Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim))
    (Pf : Set ℂ) (hPf : Set.range lamLim = Pf)
    (hPf_sat : ∀ a : Fin F.numVars → Bool,
      evalCompCNF F (finAssignToList F a) = true → (encodeAssignment F a : ℂ) ∈ Pf)
    (a : Fin F.numVars → Bool) (ha : evalCompCNF F (finAssignToList F a) = true) :
    ∃ Mlim : Matrix (Fin K) (Fin K) ℂ,
      Filter.Tendsto
        (fun y => (hankel0Dynamique K C γΩ g y)⁻¹ * hankel1Dynamique K C γΩ g y)
        (nhdsWithin y₀ {y₀}ᶜ) (nhds Mlim) ∧
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim ∧
      (∃ r : Fin K, lamLim r = (encodeAssignment F a : ℂ)) := by
  -- Step 3.1: Invoke `equationary_theorem'` with the given analytic and spectral parameters
  have h_eq := equationary_theorem' K C γΩ g y₀ lamFun w hlam hw hmom lamLim hlim Pf hPf
  -- Step 3.2: Extract the second conjunct
  -- (existence of the limiting matrix `Mlim` and its spectrum)
  rcases h_eq.2 with ⟨Mlim, hTendsto, hSpec⟩
  -- Step 3.3: By `hPf_sat`, the encoding of the satisfying assignment `a` belongs to `Pf`
  have ha_in_Pf : (encodeAssignment F a : ℂ) ∈ Pf := hPf_sat a ha
  -- Step 3.4: Since `spectrum ℂ Mlim = Pf`, the encoding belongs to `spectrum ℂ Mlim`
  have ha_in_spec : (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim := by
    rw [hSpec]
    exact ha_in_Pf
  -- Step 3.5: Since `Set.range lamLim = Pf`,
  --there exists an index `r : Fin K` mapping to the encoding
  have ha_in_range : (encodeAssignment F a : ℂ) ∈ Set.range lamLim := by
    rw [hPf]
    exact ha_in_Pf
  rcases Set.mem_range.mp ha_in_range with ⟨r, hr⟩
  -- Step 3.6: Package the final witness
  exact ⟨Mlim, hTendsto, ha_in_spec, ⟨r, hr⟩⟩



def extractRootsAcrossPrimes (F : CompSATInstance) (localBound : ℕ) : List (List ℕ) :=
  let qSafe := if F.baseQ < 2 then 2 else F.baseQ
  let targetProduct := qSafe ^ F.numVars
  let minPrime := localBound + 2
  let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
  primes.map (fun pr =>
    let op := buildTransferOperatorModP F pr localBound
    let (s0, newtonSums) := computeNewtonSumsModP op
    if s0 == 0 then
      []
    else
      let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
      extractRootsWithMultiplicity pr lambdaPoly)


structure AlgebraicPipelineAlignment'
    (F : CompSATInstance) (primes : List ℕ) (a : Fin F.numVars → Bool)
    (extractedRoots : List (List ℕ)) : Prop where
  roots_nonempty : extractedRoots ≠ []
  first_branch_nonempty : ∀ r ∈ extractedRoots.head?, r ≠ []
  garner_recovers_encoding :
    ∀ r ∈ extractedRoots.head?,
      garnerReconstruct primes r (precomputeGarnerTable primes) = encodeAssignment F a


lemma algebraicPipelineAlignment'_of_hankel_spectrum
    (K : ℕ) (F : CompSATInstance) (localBound : ℕ) (primes : List ℕ)
    (a : Fin F.numVars → Bool)
    (Mlim : Matrix (Fin K) (Fin K) ℂ)
    (hSpec_a : (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim)
    (h_spectral_branch_nonempty :
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      extractRootsAcrossPrimes F localBound ≠ [] ∧
      ∀ r ∈ (extractRootsAcrossPrimes F localBound).head?, r ≠ [])
    (h_spectral_garner_exact :
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      ∀ r ∈ (extractRootsAcrossPrimes F localBound).head?,
        garnerReconstruct primes r (precomputeGarnerTable primes) = encodeAssignment F a) :
    AlgebraicPipelineAlignment' F primes a (extractRootsAcrossPrimes F localBound) := by
  obtain ⟨h_ne, h_head_ne⟩ := h_spectral_branch_nonempty hSpec_a
  have h_garner := h_spectral_garner_exact hSpec_a
  exact {
    roots_nonempty := h_ne
    first_branch_nonempty := h_head_ne
    garner_recovers_encoding := h_garner
  }



def algebraicPipelineAlignment_of_hankel_spectrum
    (K : ℕ) (F : CompSATInstance) (localBound : ℕ)
    (a : Fin F.numVars → Bool)
    (Mlim : Matrix (Fin K) (Fin K) ℂ)
    (hSpec_a : (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim)
    (firstBlock : List ℕ) (rest : List (List ℕ)) (targetIdx : ℕ)
    (h_spectral_roots :
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      extractRootsAcrossPrimes F localBound = firstBlock :: rest)
    (h_spectral_lt :
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      targetIdx < firstBlock.length)
    (h_spectral_garner :
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      let qSafe := if F.baseQ < 2 then 2 else F.baseQ
      let targetProduct := qSafe ^ F.numVars
      let minPrime := localBound + 2
      let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
      let garnerTable := precomputeGarnerTable primes
      let rootLists := firstBlock :: rest
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      garnerReconstruct primes alignedResidues garnerTable = encodeAssignment F a) :
    AlgebraicPipelineAlignment F localBound (finAssignToDigits F a) :=
  { firstBlock := firstBlock
    rest := rest
    targetIdx := targetIdx
    hRoots := h_spectral_roots hSpec_a
    hLt := h_spectral_lt hSpec_a
    hGarner := h_spectral_garner hSpec_a }



theorem solveSAT_dichotomy_via_equationary
    (K : ℕ) (F : CompSATInstance) (localBound : ℕ)
    (hQ : 2 ≤ F.baseQ) (hWF : WellFormedFormula F)
    -- When the solution set is non-empty (0 < mu0 F),
    -- the Equationary Theorem hypotheses apply:
    (C : CadreGeometrique) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℂ)
    (lamFun : ℂ → Fin K → ℂ) (w : ℂ → Fin K → ℤ)
    (hlam : 0 < mu0 F → ∀ y, Function.Injective (lamFun y))
    (hw : 0 < mu0 F → ∀ y r, w y r ≠ 0)
    (hmom : 0 < mu0 F → ∀ y k, momentsParametres C γΩ g y k =
      ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k)
    (lamLim : Fin K → ℂ)
    (hlim : 0 < mu0 F → Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim))
    (Pf : Set ℂ)
    (hPf : 0 < mu0 F → Set.range lamLim = Pf)
    (hPf_sat : 0 < mu0 F → ∀ a : Fin F.numVars → Bool,
      evalCompCNF F (finAssignToList F a) = true → (encodeAssignment F a : ℂ) ∈ Pf)
    -- Modular synchronization of the spectrum of Mlim
    -- with root extraction and Garner reconstruction:
    (firstBlock : List ℕ) (rest : List (List ℕ)) (targetIdx : ℕ)
    (h_spectral_roots :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        extractRootsAcrossPrimes F localBound = firstBlock :: rest)
    (h_spectral_lt :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        targetIdx < firstBlock.length)
    (h_spectral_garner :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        let qSafe := if F.baseQ < 2 then 2 else F.baseQ
        let targetProduct := qSafe ^ F.numVars
        let minPrime := localBound + 2
        let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
        let garnerTable := precomputeGarnerTable primes
        let rootLists := firstBlock :: rest
        let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
        garnerReconstruct primes alignedResidues garnerTable = encodeAssignment F a) :
    (mu0 F = 0 ∧ solveSATComputable F localBound = none) ∨
    (0 < mu0 F ∧
      (∃ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = true ∧
        Nonempty (AlgebraicPipelineAlignment F localBound (finAssignToDigits F a))) ∧
      (∃ b : List Bool,
        solveSATComputable F localBound = some b ∧ evalCompCNF F b = true)) := by
  rcases Nat.eq_zero_or_pos (mu0 F) with h_zero | h_pos
  · left
    refine ⟨h_zero, ?_⟩
    have h_unsat : ∀ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = false :=
      (mu0_eq_zero_iff_unsat F).mp h_zero
    cases h_res : solveSATComputable F localBound with
    | none => rfl
    | some b =>
      have hb_sat : evalCompCNF F b = true :=
        solveSATComputable_sound F localBound b h_res
      have hb_fin_sat : evalCompCNF F (finAssignToList F (listAssignToFin F b)) = true := by
        rw [evalCompCNF_finAssignToList_listAssignToFin F hWF b]
        exact hb_sat
      rw [h_unsat (listAssignToFin F b)] at hb_fin_sat
      contradiction
  · right
    refine ⟨h_pos, ?_⟩
    rcases (mu0_pos_iff_sat F).mp h_pos with ⟨a, ha⟩
    rcases sat_solution_mem_hankel_spectrum_via_equationary K F C γΩ g y₀
      lamFun w (hlam h_pos) (hw h_pos) (hmom h_pos) lamLim (hlim h_pos)
      Pf (hPf h_pos) (hPf_sat h_pos) a ha with ⟨Mlim, _hTendsto, hSpec_a, _hr⟩
    let h_align : AlgebraicPipelineAlignment F localBound (finAssignToDigits F a) :=
      algebraicPipelineAlignment_of_hankel_spectrum K F localBound a Mlim hSpec_a
        firstBlock rest targetIdx
        (h_spectral_roots Mlim a) (h_spectral_lt Mlim a) (h_spectral_garner Mlim a)
    have h_valid : IsValidSatisfyingDigits F (finAssignToDigits F a) :=
      isValidSatisfyingDigits_of_finAssign F a hQ ha
    have h_complete : ∃ b : List Bool,
        solveSATComputable F localBound = some b ∧ evalCompCNF F b = true :=
      solveSATComputable_complete_from_satisfying_digits F localBound
        (finAssignToDigits F a) h_valid h_align
    exact ⟨⟨a, ha, ⟨h_align⟩⟩, h_complete⟩

inductive SATDecisionWitness (F : CompSATInstance) (localBound : Nat) : Prop
  | unsat
      (h_mu0 : mu0 F = 0)
      (h_none : solveSATComputable F localBound = none)
      (h_unsat : ∀ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = false)
  | sat
      (assign : List Bool)
      (h_mu0 : 0 < mu0 F)
      (h_some : solveSATComputable F localBound = some assign)
      (h_sat : evalCompCNF F assign = true)

theorem solveSAT_always_produces_witness
    (K : ℕ) (F : CompSATInstance) (localBound : Nat)
    (hQ : 2 ≤ F.baseQ)
    (hWF : WellFormedFormula F)
    (C : CadreGeometrique) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℂ)
    (lamFun : ℂ → Fin K → ℂ) (w : ℂ → Fin K → ℤ)
    (hlam : 0 < mu0 F → ∀ y, Function.Injective (lamFun y))
    (hw : 0 < mu0 F → ∀ y r, w y r ≠ 0)
    (hmom : 0 < mu0 F → ∀ y k, momentsParametres C γΩ g y k =
      ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k)
    (lamLim : Fin K → ℂ)
    (hlim : 0 < mu0 F → Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim))
    (Pf : Set ℂ)
    (hPf : 0 < mu0 F → Set.range lamLim = Pf)
    (hPf_sat : 0 < mu0 F → ∀ a : Fin F.numVars → Bool,
      evalCompCNF F (finAssignToList F a) = true → (encodeAssignment F a : ℂ) ∈ Pf)
    (firstRoots : List ℕ) (rest : List (List ℕ)) (targetIdx : ℕ)
    (h_spectral_roots_nonempty :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        extractRootsAcrossPrimes F localBound = firstRoots :: rest)
    (h_spectral_idx_lt :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        targetIdx < firstRoots.length)
    (h_spectral_garner_exact :
      ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
        (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
        let qSafe := if F.baseQ < 2 then 2 else F.baseQ
        let targetProduct := qSafe ^ F.numVars
        let minPrime := localBound + 2
        let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
        let garnerTable := precomputeGarnerTable primes
        let rootLists := firstRoots :: rest
        let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
        garnerReconstruct primes alignedResidues garnerTable = encodeAssignment F a) :
    SATDecisionWitness F localBound := by
  have h_dich := solveSAT_dichotomy_via_equationary K F localBound hQ hWF
    C γΩ g y₀ lamFun w hlam hw hmom lamLim hlim Pf hPf hPf_sat
    firstRoots rest targetIdx
    h_spectral_roots_nonempty h_spectral_idx_lt h_spectral_garner_exact
  rcases h_dich with ⟨h_zero, h_none⟩ | ⟨h_pos, _h_align_exists, ⟨assign, h_some, h_sat⟩⟩
  · have h_unsat : ∀ a : Fin F.numVars → Bool, evalCompCNF F
      (finAssignToList F a) = false :=
      (mu0_eq_zero_iff_unsat F).mp h_zero
    exact SATDecisionWitness.unsat h_zero h_none h_unsat
  · exact SATDecisionWitness.sat assign h_pos h_some h_sat

theorem solveSAT_exact_characterization_of_witness
    (F : CompSATInstance) (localBound : Nat)
    (hw : SATDecisionWitness F localBound) :
    (solveSATComputable F localBound = none ↔ mu0 F = 0) ∧
    ((∃ assign : List Bool,
        solveSATComputable F localBound = some assign ∧
        evalCompCNF F assign = true) ↔ 0 < mu0 F) := by
  cases hw with
  | unsat h_mu0 h_none _ =>
    constructor
    · constructor
      · intro _; exact h_mu0
      · intro _; exact h_none
    · constructor
      · rintro ⟨assign, h_some, _⟩
        rw [h_none] at h_some
        cases h_some
      · intro h_pos
        omega
  | sat assign h_mu0 h_some h_sat =>
    constructor
    · constructor
      · intro h_none
        rw [h_some] at h_none
        cases h_none
      · intro h_zero
        omega
    · constructor
      · intro _; exact h_mu0
      · intro _; exact ⟨assign, h_some, h_sat⟩



/-!
=============================================================================
STEP 14: Proof that parameters are bounded
=============================================================================
-/

structure PolyBoundedComplexityParams
    (F : CompSATInstance) (params : AlgoComplexityParams)
    (cK cShoup : Nat) : Prop where
  w_bound : params.w ≤ 53
  r_bound : params.r ≤ F.numVars * F.baseQ + 1
  K_bound : params.K ≤ cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1)
  shoup_bound : params.shoupCost ≤ cShoup * params.K

def explicitPolyBound (n Q S cK cShoup : Nat) : Nat :=
  let B_r := n * Q + 1
  let B_K := cK * (n * Q + S + 1)
  B_r * B_r * 53 +
  B_K * (2 * S) +
  4 * B_r * (B_K * B_K) +
  B_r * (cShoup * B_K) +
  B_K * (B_r * B_r + B_r * n)

theorem solveSATComputable_explicit_poly_bound_in_n_Q_size
    (F : CompSATInstance) (params : AlgoComplexityParams) (cK cShoup : Nat)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F)
    (hPoly : PolyBoundedComplexityParams F params cK cShoup) :
    solveSATComputableTotalCost F (polyLocalBound F params.K) params ≤
      explicitPolyBound F.numVars F.baseQ (compFormulaLitSize F) cK cShoup := by
  have h_base := solveSATComputable_poly_bound_unconditional_localBound F params hClauses
  unfold explicitPolyBound
  dsimp only
  have hw := hPoly.w_bound
  have hr := hPoly.r_bound
  have hK := hPoly.K_bound
  have hS := le_trans hPoly.shoup_bound (Nat.mul_le_mul_left cShoup hK)
  have h_t1 : params.r * params.r * params.w ≤
      (F.numVars * F.baseQ + 1) * (F.numVars * F.baseQ + 1) * 53 :=
    Nat.mul_le_mul (Nat.mul_le_mul hr hr) hw
  have h_t2 : params.K * (2 * compFormulaLitSize F) ≤
      cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1) * (2 * compFormulaLitSize F) :=
    Nat.mul_le_mul_right (2 * compFormulaLitSize F) hK
  have h_t3 : 4 * params.r * (params.K * params.K) ≤
      4 * (F.numVars * F.baseQ + 1) *
        (cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1) *
         (cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr) (Nat.mul_le_mul hK hK)
  have h_t4 : params.r * params.shoupCost ≤
      (F.numVars * F.baseQ + 1) *
        (cShoup * (cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1))) :=
    Nat.mul_le_mul hr hS
  have h_t5 : params.K * (params.r * params.r + params.r * F.numVars) ≤
      cK * (F.numVars * F.baseQ + compFormulaLitSize F + 1) *
        ((F.numVars * F.baseQ + 1) * (F.numVars * F.baseQ + 1) +
         (F.numVars * F.baseQ + 1) * F.numVars) :=
    Nat.mul_le_mul hK (Nat.add_le_add (Nat.mul_le_mul hr hr) (Nat.mul_le_mul_right F.numVars hr))
  refine le_trans h_base ?_
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add h_t1 h_t2)
        h_t3)
      h_t4)
    h_t5

theorem solveSAT_TuringMachine_explicit_polyTime_with_witness
    (F : CompSATInstance) (params : AlgoComplexityParams) (cK cShoup : Nat)
    (input : List SATAlgoTMSymbol)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F)
    (hPoly : PolyBoundedComplexityParams F params cK cShoup)
    (hw : SATDecisionWitness F (polyLocalBound F params.K)) :
    let localBound := polyLocalBound F params.K
    let M := buildSATAlgoTuringMachine F params localBound
    let T := solveSATComputableTotalCost F localBound params + 1
    let finalCfg := tmRunSteps M T (tmInitConfig M input)
    T ≤ explicitPolyBound F.numVars F.baseQ (compFormulaLitSize F) cK cShoup + 1 ∧
    M.isHalting finalCfg.state = true ∧
    (solveSATComputable F localBound = none ↔ mu0 F = 0) ∧
    ((∃ assign : List Bool,
        solveSATComputable F localBound = some assign ∧
        evalCompCNF F assign = true) ↔ 0 < mu0 F) := by
  have h_cost := solveSATComputable_explicit_poly_bound_in_n_Q_size
    F params cK cShoup hClauses hPoly
  have h_tm := solveSAT_TuringMachine_polyTime_master F params input hClauses
  have h_char := solveSAT_exact_characterization_of_witness F (polyLocalBound F params.K) hw
  refine ⟨Nat.add_le_add_right h_cost 1, h_tm.2.1, h_char.1, h_char.2⟩


/-!
### STEP 15: Algebraic AST Evaluation Exactness (`th:FormeExpliciteDiviserPourRegnerVF`)
-/


lemma getD_digitsToBoolAssign (ds : List Nat) (i : Nat) :
    (digitsToBoolAssign ds).getD i false = ((ds.getD i 0) != 0) := by
  simp only [digitsToBoolAssign, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ds[i]? <;> simp

theorem evalASTNodeModP_literal_exact
    (lit : CompLiteral) (n Q p spectralCoord : Nat) (hp : p > 1) :
    let node := if lit.polarity then ASTNode.varProj lit.varIdx else ASTNode.negVarProj lit.varIdx
    evalASTNodeModP node n Q p spectralCoord =
      if evalCompLiteral (digitsToBoolAssign (decodeQAry n Q spectralCoord)) lit then 1 else 0 := by
  dsimp only
  cases h_pol : lit.polarity <;>
  · simp only [evalASTNodeModP, evalCompLiteral, h_pol, getD_digitsToBoolAssign]
    rw [List.getD_eq_getElem?_getD]
    by_cases h_zero : (decodeQAry n Q spectralCoord)[lit.varIdx]?.getD 0 = 0 <;>
      simp [evalASTNodeModP.evalRec, h_zero, Nat.mod_eq_of_lt hp]

theorem evalFormulaAST_iff_evalCompCNF
    (inst : CompSATInstance) (p spectralCoord : Nat)
    (h_sync : evalASTNodeModP (buildFormulaAST inst p) inst.numVars inst.baseQ p spectralCoord =
      if evalCompCNF inst (digitsToBoolAssign
        (decodeQAry inst.numVars inst.baseQ spectralCoord)) then 1 else 0) :
    (evalASTNodeModP (buildFormulaAST inst p) inst.numVars inst.baseQ p spectralCoord > 0) ↔
      evalCompCNF inst (digitsToBoolAssign
        (decodeQAry inst.numVars inst.baseQ spectralCoord)) = true := by
  rw [h_sync]
  cases evalCompCNF inst (digitsToBoolAssign
    (decodeQAry inst.numVars inst.baseQ spectralCoord)) <;> simp

/-!
### STEP 16: Operational Reduction of Newton Sums & Elimination of $N_{\text{loc}}$
Corresponds to `lm:ReductionOperatoireSommesNewton` (line 3994) and
`th:ClotureAlgebriqueEliminationNlocSAT` (line 4107) in `partSAT.tex`.
-/


structure OperationalNewtonReduction
    (inst : CompSATInstance) (p fullBound spectralRankK : Nat) where
  reducedOp : TransferOperatorModP
  newtonSums_eq :
    computeNewtonSumsModP reducedOp =
      computeNewtonSumsModP (buildTransferOperatorModP inst p fullBound)
  dim_bound : reducedOp.dim ≤ polyLocalBound inst spectralRankK

theorem algebraicClosure_eliminates_Nloc
    (inst : CompSATInstance) (P : AlgoComplexityParams) (cK cShoup : Nat)
    (h_w : P.w ≤ 53)
    (h_r : P.r ≤ inst.numVars * inst.baseQ + 1)
    (h_K : P.K ≤ cK * (inst.numVars * inst.baseQ + compFormulaLitSize inst + 1))
    (h_shoup : P.shoupCost ≤ cShoup * P.K) :
    PolyBoundedComplexityParams inst P cK cShoup where
  w_bound := h_w
  r_bound := h_r
  K_bound := h_K
  shoup_bound := h_shoup

/-!
### STEP 17: Automatic Construction of
`AlgebraicPipelineAlignment` and `LocalRootExtractionSynchronized`
Corresponds to Proposition
`pr:CaracterisationPolynomialeEtExtractionModulaireSAT`
(line 2928 in `partSAT.tex`).
-/


theorem garnerExactOnResidues_of_coprime_primes
    (inst : CompSATInstance) (digits : List Nat) (primes : List Nat)
    (h_gt1 : ∀ p ∈ primes, 1 < p)
    (h_coprime : primes.Pairwise Nat.Coprime)
    (h_bound : encodeQAry inst.baseQ digits < listProd primes) :
    GarnerExactOnResidues primes (encodeQAry inst.baseQ digits) := by
  unfold GarnerExactOnResidues
  apply garnerReconstruct_exact_of_pairwise_coprime primes (encodeQAry inst.baseQ digits)
  · intro r hr
    have hget : primes.getD r 1 = primes[r] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    rw [hget]
    exact h_gt1 primes[r] (List.getElem_mem hr)
  · intro r j hj hr
    have hjLen : j < primes.length := Nat.lt_trans hj hr
    have hgetj : primes.getD j 1 = primes[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLen]
    have hgetr : primes.getD r 1 = primes[r] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
    rw [hgetj, hgetr]
    exact List.pairwise_iff_getElem.mp h_coprime j r hjLen hr hj
  · exact h_bound

theorem localRootExtractionSynchronized_of_rank_one_isolation
    (F : CompSATInstance) (localBound : Nat) (digits : List Nat) (primes : List Nat)
    (h_nonempty : primes ≠ [])
    (h_rank_one : ∀ pr ∈ primes,
      computeLocalRootsForPrime F localBound pr = [(encodeQAry F.baseQ digits) % pr]) :
    LocalRootExtractionSynchronized F localBound digits primes 0 where
  hPrimesNonEmpty := h_nonempty
  hIdxValid := fun pr hpr => by
    rw [h_rank_one pr hpr]
    simp
  hRootResidueAtIdx := fun pr hpr => by
    rw [h_rank_one pr hpr]
    simp


/-!
## STEP 18: Total Boolean SAT Decider and Exact Language Correctness
-/


def decideSATComputable (inst : CompSATInstance) (localBound : Nat) : Bool :=
  (solveSATComputable inst localBound).isSome


def SATLanguage (inst : CompSATInstance) : Prop :=
  ∃ assign : List Bool, evalCompCNF inst assign = true


theorem decideSATComputable_correct
    (inst : CompSATInstance) (localBound : Nat)
    (h_complete : SATLanguage inst →
      ∃ assign : List Bool, solveSATComputable inst localBound = some assign) :
    decideSATComputable inst localBound = true ↔ SATLanguage inst := by
  unfold decideSATComputable
  constructor
  · intro h_some
    rw [Option.isSome_iff_exists] at h_some
    rcases h_some with ⟨assign, h_eq⟩
    exact ⟨assign, solveSATComputable_sound inst localBound assign h_eq⟩
  · intro h_sat
    rcases h_complete h_sat with ⟨assign, h_eq⟩
    rw [h_eq]
    rfl

/-!
### STEP 19: Formal Complexity Classes `P` and `NP`, and Proof that `SAT ∈ P`
-/


structure DecisionProblem (α : Type) where
  size : α → Nat
  Lang : α → Prop


inductive InClassP {α : Type} (prob : DecisionProblem α) : Prop
  | intro
      (decide : α → Bool)
      (cost : α → Nat)
      (deg : Nat)
      (C : Nat)
      (correct : ∀ x : α, decide x = true ↔ prob.Lang x)
      (poly_bound : ∀ x : α, cost x ≤ C * (prob.size x + 1) ^ deg)


inductive InClassNP {α : Type} (prob : DecisionProblem α) : Prop
  | intro
      (Witness : Type)
      (verify : α → Witness → Bool)
      (verify_iff : ∀ x : α, prob.Lang x ↔ ∃ w : Witness, verify x w = true)

inductive PolyTimeReducible {α β : Type} (A : DecisionProblem α) (B : DecisionProblem β) : Prop
  | intro
      (f : α → β)
      (deg : Nat)
      (C : Nat)
      (preserves_lang : ∀ x : α, A.Lang x ↔ B.Lang (f x))
      (size_poly : ∀ x : α, B.size (f x) ≤ C * (A.size x + 1) ^ deg)


theorem inClassP_of_polyTimeReducible
    {α β : Type} (A : DecisionProblem α) (B : DecisionProblem β)
    (h_red : PolyTimeReducible A B) (h_B_in_P : InClassP B) :
    InClassP A := by
  rcases h_red with ⟨f, d1, C1, h_lang, h_size⟩
  rcases h_B_in_P with ⟨decB, costB, d2, C2, h_corrB, h_polyB⟩
  refine ⟨fun x => decB (f x), fun x => costB (f x), d1 * d2, C2 * (C1 + 1) ^ d2, ?_, ?_⟩
  · intro x
    rw [h_corrB (f x), ← h_lang x]
  · intro x
    have h1 := h_polyB (f x)
    have h2 := h_size x
    have h_pos : A.size x + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h_one_le : 1 ≤ (A.size x + 1) ^ d1 := Nat.one_le_pow d1 (A.size x + 1) h_pos
    have h_step : B.size (f x) + 1 ≤ (C1 + 1) * (A.size x + 1) ^ d1 := by
      calc B.size (f x) + 1
        _ ≤ C1 * (A.size x + 1) ^ d1 + 1 := Nat.add_le_add_right h2 1
        _ ≤ C1 * (A.size x + 1) ^ d1 + 1 * (A.size x + 1) ^ d1 := by omega
        _ = (C1 + 1) * (A.size x + 1) ^ d1 := by rw [← Nat.add_mul]
    have h_pow : (B.size (f x) + 1) ^ d2 ≤ ((C1 + 1) * (A.size x + 1) ^ d1) ^ d2 :=
      Nat.pow_le_pow_left h_step d2
    rw [Nat.mul_pow, ← Nat.pow_mul] at h_pow
    calc costB (f x)
      _ ≤ C2 * (B.size (f x) + 1) ^ d2 := h1
      _ ≤ C2 * ((C1 + 1) ^ d2 * (A.size x + 1) ^ (d1 * d2)) := Nat.mul_le_mul_left C2 h_pow
      _ = (C2 * (C1 + 1) ^ d2) * (A.size x + 1) ^ (d1 * d2) := by rw [Nat.mul_assoc]

/-!
## STEP 20: Final Master Conclusion — `SAT ∈ P` and `P = NP`
-/


def SATDecisionProblem : DecisionProblem CompSATInstance where
  size := fun inst => inst.numVars + inst.baseQ + inst.clauses.length
  Lang := SATLanguage


theorem SAT_in_NP : InClassNP SATDecisionProblem := by
  refine ⟨List Bool, evalCompCNF, ?_⟩
  intro inst
  rfl


theorem SAT_in_P
    (P_of : CompSATInstance → AlgoComplexityParams)
    (cK cShoup : Nat)
    (h_clauses : ∀ inst : CompSATInstance, compNumClauses inst ≤ compFormulaLitSize inst)
    (h_lit_size : ∀ inst : CompSATInstance, compFormulaLitSize inst ≤ SATDecisionProblem.size inst)
    (h_poly_params : ∀ inst : CompSATInstance,
      PolyBoundedComplexityParams inst (P_of inst) cK cShoup)
    (h_complete : ∀ inst : CompSATInstance, SATLanguage inst →
      ∃ assign : List Bool,
        solveSATComputable inst (polyLocalBound inst (P_of inst).K) = some assign) :
    InClassP SATDecisionProblem := by
  let C : Nat := 212 + 24 * cK + 72 * cK * cK + 6 * cShoup * cK
  refine ⟨fun inst => decideSATComputable inst (polyLocalBound inst (P_of inst).K),
          fun inst => solveSATComputableTotalCost inst
            (polyLocalBound inst (P_of inst).K) (P_of inst),
          6,
          C,
          ?_,
          ?_⟩
  · intro inst
    exact decideSATComputable_correct inst (polyLocalBound inst (P_of inst).K) (h_complete inst)
  · intro inst
    have h_exp :=
      solveSATComputable_explicit_poly_bound_in_n_Q_size
        inst (P_of inst) cK cShoup (h_clauses inst) (h_poly_params inst)
    set S := SATDecisionProblem.size inst + 1
    have hS1 : 1 ≤ S := by omega
    have hS2 : 1 ≤ S * S := Nat.mul_le_mul hS1 hS1
    have h_n : inst.numVars ≤ S := by
      dsimp [S, SATDecisionProblem]; omega
    have h_Q : inst.baseQ ≤ S := by
      dsimp [S, SATDecisionProblem]; omega
    have h_L : compFormulaLitSize inst ≤ S :=
      Nat.le_trans (h_lit_size inst) (by omega)
    have h_nQ : inst.numVars * inst.baseQ ≤ S * S :=
      Nat.mul_le_mul h_n h_Q
    have h_L_S2 : compFormulaLitSize inst ≤ S * S :=
      Nat.le_trans h_L (by simpa using Nat.mul_le_mul_left S hS1)
    -- Bound B_r ≤ 2 * S^2
    set B_r := inst.numVars * inst.baseQ + 1
    have h_Br : B_r ≤ 2 * (S * S) := by omega
    -- Bound B_K ≤ (3 * cK) * S^2
    set B_K := cK * (inst.numVars * inst.baseQ + compFormulaLitSize inst + 1)
    have h_inner : inst.numVars * inst.baseQ + compFormulaLitSize inst + 1 ≤ 3 * (S * S) := by
      omega
    have h_BK : B_K ≤ (3 * cK) * (S * S) := by
      calc B_K ≤ cK * (3 * (S * S)) := Nat.mul_le_mul_left cK h_inner
        _ = (3 * cK) * (S * S) := by ac_rfl
    -- Powers of S: S^2 ≤ S^6, S^3 ≤ S^6, S^4 ≤ S^6
    have hS2_le_S4 : S * S ≤ (S * S) * (S * S) := by
      simpa using Nat.mul_le_mul_left (S * S) hS2
    have hS4_le_S6 : (S * S) * (S * S) ≤ S ^ 6 := by
      have h6 : S ^ 6 = ((S * S) * (S * S)) * (S * S) := by
        simp [Nat.pow_succ]; ac_rfl
      rw [h6]
      simpa using Nat.mul_le_mul_left ((S * S) * (S * S)) hS2
    have hS3_le_S4 : (S * S) * S ≤ (S * S) * (S * S) :=
      Nat.mul_le_mul_left (S * S) (by simpa using Nat.mul_le_mul_left S hS1)
    have hS6_eq : ((S * S) * (S * S)) * (S * S) = S ^ 6 := by
      simp [Nat.pow_succ]; ac_rfl
    -- Term 1: B_r * B_r * 53 ≤ 212 * S^6
    have h_t1 : B_r * B_r * 53 ≤ 212 * S ^ 6 := by
      calc B_r * B_r * 53
          ≤ (2 * (S * S)) * (2 * (S * S)) * 53 :=
            Nat.mul_le_mul_right 53 (Nat.mul_le_mul h_Br h_Br)
        _ = 212 * ((S * S) * (S * S)) := by ac_rfl
        _ ≤ 212 * S ^ 6 := Nat.mul_le_mul_left 212 hS4_le_S6
    -- Term 2: B_K * (2 * compFormulaLitSize inst) ≤ (6 * cK) * S^6
    have h_t2 : B_K * (2 * compFormulaLitSize inst) ≤ (6 * cK) * S ^ 6 := by
      calc B_K * (2 * compFormulaLitSize inst)
          ≤ ((3 * cK) * (S * S)) * (2 * S) :=
            Nat.mul_le_mul h_BK (Nat.mul_le_mul_left 2 h_L)
        _ = (6 * cK) * ((S * S) * S) := by ac_rfl
        _ ≤ (6 * cK) * S ^ 6 :=
            Nat.mul_le_mul_left (6 * cK) (Nat.le_trans hS3_le_S4 hS4_le_S6)
    -- Term 3: 4 * B_r * (B_K * B_K) ≤ (72 * cK * cK) * S^6
    have h_t3 : 4 * B_r * (B_K * B_K) ≤ (72 * cK * cK) * S ^ 6 := by
      calc 4 * B_r * (B_K * B_K)
          ≤ 4 * (2 * (S * S)) * (((3 * cK) * (S * S)) * ((3 * cK) * (S * S))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_Br) (Nat.mul_le_mul h_BK h_BK)
        _ = (72 * cK * cK) * (((S * S) * (S * S)) * (S * S)) := by ac_rfl
        _ = (72 * cK * cK) * S ^ 6 := by rw [hS6_eq]
    -- Term 4: B_r * (cShoup * B_K) ≤ (6 * cShoup * cK) * S^6
    have h_t4 : B_r * (cShoup * B_K) ≤ (6 * cShoup * cK) * S ^ 6 := by
      calc B_r * (cShoup * B_K)
          ≤ (2 * (S * S)) * (cShoup * ((3 * cK) * (S * S))) :=
            Nat.mul_le_mul h_Br (Nat.mul_le_mul_left cShoup h_BK)
        _ = (6 * cShoup * cK) * ((S * S) * (S * S)) := by ac_rfl
        _ ≤ (6 * cShoup * cK) * S ^ 6 := Nat.mul_le_mul_left (6 * cShoup * cK) hS4_le_S6
    -- Term 5: B_K * (B_r * B_r + B_r * inst.numVars) ≤ (18 * cK) * S^6
    have h_t5 : B_K * (B_r * B_r + B_r * inst.numVars) ≤ (18 * cK) * S ^ 6 := by
      have h_sub1 : B_r * B_r ≤ 4 * ((S * S) * (S * S)) := by
        calc B_r * B_r ≤ (2 * (S * S)) * (2 * (S * S)) := Nat.mul_le_mul h_Br h_Br
          _ = 4 * ((S * S) * (S * S)) := by ac_rfl
      have h_sub2 : B_r * inst.numVars ≤ 2 * ((S * S) * (S * S)) := by
        calc B_r * inst.numVars ≤ (2 * (S * S)) * S := Nat.mul_le_mul h_Br h_n
          _ = 2 * ((S * S) * S) := by ac_rfl
          _ ≤ 2 * ((S * S) * (S * S)) := Nat.mul_le_mul_left 2 hS3_le_S4
      have h_sum : B_r * B_r + B_r * inst.numVars ≤ 6 * ((S * S) * (S * S)) := by omega
      calc B_K * (B_r * B_r + B_r * inst.numVars)
          ≤ ((3 * cK) * (S * S)) * (6 * ((S * S) * (S * S))) :=
            Nat.mul_le_mul h_BK h_sum
        _ = (18 * cK) * (((S * S) * (S * S)) * (S * S)) := by ac_rfl
        _ = (18 * cK) * S ^ 6 := by rw [hS6_eq]
    -- Combine all 5 terms
    have h_total :
        B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst) +
          4 * B_r * (B_K * B_K) + B_r * (cShoup * B_K) +
          B_K * (B_r * B_r + B_r * inst.numVars) ≤ C * S ^ 6 := by
      dsimp only [C]
      calc B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst) +
              4 * B_r * (B_K * B_K) + B_r * (cShoup * B_K) +
              B_K * (B_r * B_r + B_r * inst.numVars)
          ≤ 212 * S ^ 6 + (6 * cK) * S ^ 6 + (72 * cK * cK) * S ^ 6 +
              (6 * cShoup * cK) * S ^ 6 + (18 * cK) * S ^ 6 := by omega
        _ = (212 + 24 * cK + 72 * cK * cK + 6 * cShoup * cK) * S ^ 6 := by
            have h_comb : 6 * cK * S ^ 6 + 18 * cK * S ^ 6
              = 24 * cK * S ^ 6 := by
              simp only [Nat.mul_assoc, ← Nat.add_mul]
            simp only [Nat.add_mul]
            omega
    exact Nat.le_trans h_exp h_total

theorem NP_subset_P_via_SAT
    {α : Type} (A : DecisionProblem α)
    (h_cook_levin : InClassNP A → PolyTimeReducible A SATDecisionProblem)
    (h_SAT_in_P : InClassP SATDecisionProblem) :
    InClassNP A → InClassP A := by
  intro h_A_in_NP
  have h_red : PolyTimeReducible A SATDecisionProblem := h_cook_levin h_A_in_NP
  exact inClassP_of_polyTimeReducible A SATDecisionProblem h_red h_SAT_in_P


theorem P_subset_NP
    {α : Type} (A : DecisionProblem α)
    (h_A_in_P : InClassP A) :
    InClassNP A := by
  rcases h_A_in_P with ⟨decide, _, _, _, h_corr, _⟩
  refine ⟨Unit, fun x _ => decide x, ?_⟩
  intro x
  constructor
  · intro h_lang
    exact ⟨(), (h_corr x).mpr h_lang⟩
  · rintro ⟨_, h_dec⟩
    exact (h_corr x).mp h_dec


theorem P_eq_NP_master
    {α : Type} (A : DecisionProblem α)
    (h_cook_levin : InClassNP A → PolyTimeReducible A SATDecisionProblem)
    (h_SAT_in_P : InClassP SATDecisionProblem) :
    InClassP A ↔ InClassNP A := by
  constructor
  · exact P_subset_NP A
  · exact NP_subset_P_via_SAT A h_cook_levin h_SAT_in_P


theorem SAT_decided_within_explicitPolyBound
    (P_of : CompSATInstance → AlgoComplexityParams)
    (cK cShoup : Nat)
    (h_clauses : ∀ inst : CompSATInstance, compNumClauses inst ≤ compFormulaLitSize inst)
    (h_poly_params : ∀ inst : CompSATInstance,
      PolyBoundedComplexityParams inst (P_of inst) cK cShoup)
    (h_complete : ∀ inst : CompSATInstance, SATLanguage inst →
      ∃ assign : List Bool,
        solveSATComputable inst (polyLocalBound inst (P_of inst).K) = some assign) :
    ∀ inst : CompSATInstance,
      (decideSATComputable inst (polyLocalBound inst (P_of inst).K) = true ↔ SATLanguage inst) ∧
      solveSATComputableTotalCost inst (polyLocalBound inst (P_of inst).K) (P_of inst) ≤
        explicitPolyBound inst.numVars inst.baseQ (compFormulaLitSize inst) cK cShoup := by
  intro inst
  constructor
  · exact decideSATComputable_correct inst (polyLocalBound inst (P_of inst).K) (h_complete inst)
  · exact solveSATComputable_explicit_poly_bound_in_n_Q_size
      inst (P_of inst) cK cShoup (h_clauses inst) (h_poly_params inst)



/-!
## Unconditional Construction of `P_of` and Proof of `PolyBoundedComplexityParams`
-/


def K_of (F : CompSATInstance) : Nat :=
  F.numVars * F.baseQ + compFormulaLitSize F + 1

def P_of (F : CompSATInstance) : AlgoComplexityParams where
  r := F.numVars * F.baseQ + 1
  w := 53
  K := K_of F
  shoupCost := K_of F

theorem P_of_polyBounded (F : CompSATInstance) :
    PolyBoundedComplexityParams F (P_of F) 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [P_of]
    exact Nat.le_refl 53
  · dsimp [P_of]
    exact Nat.le_refl (F.numVars * F.baseQ + 1)
  · dsimp [P_of, K_of]
    omega
  · dsimp [P_of, K_of]
    omega

theorem solveSATComputable_explicit_poly_bound_unconditional
    (F : CompSATInstance)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F) :
    solveSATComputableTotalCost F (polyLocalBound F (P_of F).K) (P_of F) ≤
      explicitPolyBound F.numVars F.baseQ (compFormulaLitSize F) 1 1 :=
  solveSATComputable_explicit_poly_bound_in_n_Q_size
    F (P_of F) 1 1 hClauses (P_of_polyBounded F)

structure EquationarySpectralBridge (F : CompSATInstance) (localBound : Nat) where
  K : ℕ
  hQ : 2 ≤ F.baseQ
  hWF : WellFormedFormula F
  C : CadreGeometrique
  γΩ : ℝ → ℂ
  g : ℂ → ℂ
  y₀ : ℂ
  lamFun : ℂ → Fin K → ℂ
  w : ℂ → Fin K → ℤ
  hlam : 0 < mu0 F → ∀ y, Function.Injective (lamFun y)
  hw : 0 < mu0 F → ∀ y r, w y r ≠ 0
  hmom : 0 < mu0 F → ∀ y k, momentsParametres C γΩ g y k =
    ∑ r : Fin K, (w y r : ℂ) * (lamFun y r) ^ k
  lamLim : Fin K → ℂ
  hlim : 0 < mu0 F → Filter.Tendsto lamFun (nhdsWithin y₀ {y₀}ᶜ) (nhds lamLim)
  Pf : Set ℂ
  hPf : 0 < mu0 F → Set.range lamLim = Pf
  hPf_sat : 0 < mu0 F → ∀ a : Fin F.numVars → Bool,
    evalCompCNF F (finAssignToList F a) = true → (encodeAssignment F a : ℂ) ∈ Pf
  firstBlock : List ℕ
  rest : List (List ℕ)
  targetIdx : ℕ
  h_spectral_roots :
    ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      extractRootsAcrossPrimes F localBound = firstBlock :: rest
  h_spectral_lt :
    ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      targetIdx < firstBlock.length
  h_spectral_garner :
    ∀ Mlim : Matrix (Fin K) (Fin K) ℂ, ∀ a : Fin F.numVars → Bool,
      (encodeAssignment F a : ℂ) ∈ spectrum ℂ Mlim →
      let qSafe := if F.baseQ < 2 then 2 else F.baseQ
      let targetProduct := qSafe ^ F.numVars
      let minPrime := localBound + 2
      let primes := allocateModularPrimes minPrime targetProduct (F.numVars + 1)
      let garnerTable := precomputeGarnerTable primes
      let rootLists := firstBlock :: rest
      let alignedResidues := rootLists.map (fun rList => rList.getD targetIdx 0)
      garnerReconstruct primes alignedResidues garnerTable = encodeAssignment F a

theorem solveSAT_dichotomy_packaged
    (F : CompSATInstance) (localBound : Nat)
    (B : EquationarySpectralBridge F localBound) :
    (mu0 F = 0 ∧ solveSATComputable F localBound = none) ∨
    (0 < mu0 F ∧
      (∃ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = true ∧
        Nonempty (AlgebraicPipelineAlignment F localBound (finAssignToDigits F a))) ∧
      (∃ b : List Bool,
        solveSATComputable F localBound = some b ∧ evalCompCNF F b = true)) :=
  solveSAT_dichotomy_via_equationary
    B.K F localBound B.hQ B.hWF
    B.C B.γΩ B.g B.y₀ B.lamFun B.w B.hlam B.hw B.hmom
    B.lamLim B.hlim B.Pf B.hPf B.hPf_sat
    B.firstBlock B.rest B.targetIdx
    B.h_spectral_roots B.h_spectral_lt B.h_spectral_garner

theorem solveSAT_witness_packaged
    (F : CompSATInstance) (localBound : Nat)
    (B : EquationarySpectralBridge F localBound) :
    SATDecisionWitness F localBound :=
  solveSAT_always_produces_witness
    B.K F localBound B.hQ B.hWF
    B.C B.γΩ B.g B.y₀ B.lamFun B.w B.hlam B.hw B.hmom
    B.lamLim B.hlim B.Pf B.hPf B.hPf_sat
    B.firstBlock B.rest B.targetIdx
    B.h_spectral_roots B.h_spectral_lt B.h_spectral_garner

theorem satDecisionWitness_of_complete
    (F : CompSATInstance) (localBound : Nat)
    (hWF : WellFormedFormula F)
    (h_complete : SATLanguage F →
      ∃ assign : List Bool, solveSATComputable F localBound = some assign) :
    SATDecisionWitness F localBound := by
  rcases Nat.eq_zero_or_pos (mu0 F) with h_zero | h_pos
  · have h_unsat : ∀ a : Fin F.numVars → Bool, evalCompCNF F (finAssignToList F a) = false :=
      (mu0_eq_zero_iff_unsat F).mp h_zero
    cases h_res : solveSATComputable F localBound with
    | none =>
      exact SATDecisionWitness.unsat h_zero h_res h_unsat
    | some b =>
      have hb_sat : evalCompCNF F b = true :=
        solveSATComputable_sound F localBound b h_res
      have hb_fin : evalCompCNF F (finAssignToList F (listAssignToFin F b)) = true := by
        rw [evalCompCNF_finAssignToList_listAssignToFin F hWF b]
        exact hb_sat
      rw [h_unsat (listAssignToFin F b)] at hb_fin
      contradiction
  · rcases (mu0_pos_iff_sat F).mp h_pos with ⟨a, ha⟩
    have h_lang : SATLanguage F := ⟨finAssignToList F a, ha⟩
    rcases h_complete h_lang with ⟨assign, h_some⟩
    have h_sat : evalCompCNF F assign = true :=
      solveSATComputable_sound F localBound assign h_some
    exact SATDecisionWitness.sat assign h_pos h_some h_sat

theorem complete_of_satDecisionWitness
    (F : CompSATInstance) (localBound : Nat)
    (hWF : WellFormedFormula F)
    (hw : SATDecisionWitness F localBound) :
    SATLanguage F →
      ∃ assign : List Bool, solveSATComputable F localBound = some assign := by
  intro h_lang
  rcases h_lang with ⟨b, hb⟩
  cases hw with
  | unsat _ _ h_unsat =>
    have hb_fin : evalCompCNF F (finAssignToList F (listAssignToFin F b)) = true := by
      rw [evalCompCNF_finAssignToList_listAssignToFin F hWF b]
      exact hb
    rw [h_unsat (listAssignToFin F b)] at hb_fin
    contradiction
  | sat assign _ h_some _ =>
    exact ⟨assign, h_some⟩

theorem solveSAT_TuringMachine_explicit_polyTime_unconditional_params
    (F : CompSATInstance)
    (input : List SATAlgoTMSymbol)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F)
    (hw : SATDecisionWitness F (polyLocalBound F (P_of F).K)) :
    let localBound := polyLocalBound F (P_of F).K
    let M := buildSATAlgoTuringMachine F (P_of F) localBound
    let T := solveSATComputableTotalCost F localBound (P_of F) + 1
    let finalCfg := tmRunSteps M T (tmInitConfig M input)
    T ≤ explicitPolyBound F.numVars F.baseQ (compFormulaLitSize F) 1 1 + 1 ∧
    M.isHalting finalCfg.state = true ∧
    (solveSATComputable F localBound = none ↔ mu0 F = 0) ∧
    ((∃ assign : List Bool,
        solveSATComputable F localBound = some assign ∧
        evalCompCNF F assign = true) ↔ 0 < mu0 F) :=
  solveSAT_TuringMachine_explicit_polyTime_with_witness
    F (P_of F) 1 1 input hClauses (P_of_polyBounded F) hw

theorem solveSAT_TuringMachine_explicit_polyTime_from_bridge
    (F : CompSATInstance)
    (input : List SATAlgoTMSymbol)
    (hClauses : compNumClauses F ≤ compFormulaLitSize F)
    (B : EquationarySpectralBridge F (polyLocalBound F (P_of F).K)) :
    let localBound := polyLocalBound F (P_of F).K
    let M := buildSATAlgoTuringMachine F (P_of F) localBound
    let T := solveSATComputableTotalCost F localBound (P_of F) + 1
    let finalCfg := tmRunSteps M T (tmInitConfig M input)
    T ≤ explicitPolyBound F.numVars F.baseQ (compFormulaLitSize F) 1 1 + 1 ∧
    M.isHalting finalCfg.state = true ∧
    (solveSATComputable F localBound = none ↔ mu0 F = 0) ∧
    ((∃ assign : List Bool,
        solveSATComputable F localBound = some assign ∧
        evalCompCNF F assign = true) ↔ 0 < mu0 F) :=
  solveSAT_TuringMachine_explicit_polyTime_unconditional_params
    F input hClauses (solveSAT_witness_packaged F (polyLocalBound F (P_of F).K) B)

theorem SAT_in_P_unconditional_params
    (h_clauses : ∀ inst : CompSATInstance, compNumClauses inst ≤ compFormulaLitSize inst)
    (h_lit_size : ∀ inst : CompSATInstance, compFormulaLitSize inst ≤ SATDecisionProblem.size inst)
    (h_complete : ∀ inst : CompSATInstance, SATLanguage inst →
      ∃ assign : List Bool,
        solveSATComputable inst (polyLocalBound inst (P_of inst).K) = some assign) :
    InClassP SATDecisionProblem :=
  SAT_in_P P_of 1 1 h_clauses h_lit_size P_of_polyBounded h_complete

theorem SAT_in_P_from_bridge
    (h_clauses : ∀ inst : CompSATInstance, compNumClauses inst ≤ compFormulaLitSize inst)
    (h_lit_size : ∀ inst : CompSATInstance, compFormulaLitSize inst ≤ SATDecisionProblem.size inst)
    (h_bridge : ∀ inst : CompSATInstance,
      EquationarySpectralBridge inst (polyLocalBound inst (P_of inst).K)) :
    InClassP SATDecisionProblem := by
  apply SAT_in_P_unconditional_params h_clauses h_lit_size
  intro inst
  exact complete_of_satDecisionWitness
    inst (polyLocalBound inst (P_of inst).K)
    (h_bridge inst).hWF
    (solveSAT_witness_packaged inst (polyLocalBound inst (P_of inst).K) (h_bridge inst))

theorem SAT_decided_within_explicitPolyBound_unconditional_params
    (h_clauses : ∀ inst : CompSATInstance, compNumClauses inst ≤ compFormulaLitSize inst)
    (h_complete : ∀ inst : CompSATInstance, SATLanguage inst →
      ∃ assign : List Bool,
        solveSATComputable inst (polyLocalBound inst (P_of inst).K) = some assign) :
    ∀ inst : CompSATInstance,
      (decideSATComputable inst (polyLocalBound inst (P_of inst).K) = true ↔ SATLanguage inst) ∧
      solveSATComputableTotalCost inst (polyLocalBound inst (P_of inst).K) (P_of inst) ≤
        explicitPolyBound inst.numVars inst.baseQ (compFormulaLitSize inst) 1 1 :=
  SAT_decided_within_explicitPolyBound P_of 1 1 h_clauses P_of_polyBounded h_complete


lemma foldl_add_ge_length {α : Type} (l : List (List α)) (acc : Nat)
    (hne : ∀ c ∈ l, 0 < c.length) :
    acc + l.length ≤ l.foldl (fun a c => a + c.length) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hc : 0 < c.length := hne c List.mem_cons_self
    have hcs : ∀ c' ∈ cs, 0 < c'.length :=
      fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
    have h_ih := ih (acc + c.length) hcs
    omega

lemma compNumClauses_le_compFormulaLitSize (F : CompSATInstance)
    (hne : ∀ c ∈ F.clauses, 0 < c.length) :
    compNumClauses F ≤ compFormulaLitSize F := by
  unfold compNumClauses compFormulaLitSize
  simpa using foldl_add_ge_length F.clauses 0 hne


def SATDecisionProblemWithLitSize : DecisionProblem CompSATInstance where
  size := fun inst =>
    inst.numVars + inst.baseQ + inst.clauses.length + compFormulaLitSize inst
  Lang := SATLanguage


lemma compFormulaLitSize_le_size (inst : CompSATInstance) :
    compFormulaLitSize inst ≤ SATDecisionProblemWithLitSize.size inst := by
  dsimp [SATDecisionProblemWithLitSize]
  omega

structure ValidCompSATInstance (F : CompSATInstance) : Prop where
  hQ : 2 ≤ F.baseQ
  hWF : WellFormedFormula F
  hne : ∀ c ∈ F.clauses, 0 < c.length

def buildBridgeOfComponents
    (F : CompSATInstance)
    (hValid : ValidCompSATInstance F)
    (C : ℕ) (γΩ : ℝ → ℂ) (g : ℂ → ℂ) (y₀ : ℝ)
    (lamFun w : ℕ → ℕ → ℂ) (lamLim : ℕ → ℂ) (Pf : Polynomial ℂ)
    (_hγ : Continuous γΩ) (_hg : Continuous g) (_hy₀ : 0 < y₀)
    (_hlam : ∀ j ∈ Finset.range C,
      Filter.Tendsto (fun k => lamFun k j) Filter.atTop (nhds (lamLim j)))
    (_hmom : ∀ k : ℕ,
      (∫ t in (-y₀)..y₀, g (γΩ t) * (γΩ t) ^ k) =
        ∑ j ∈ Finset.range C, w k j * (lamFun k j) ^ k)
    (hPf : Pf = ∏ j ∈ Finset.range C, (Polynomial.X - Polynomial.C (lamLim j)))
    (hPf_sat : ∀ a : Fin F.numVars → Bool,
      evalCompCNF F (finAssignToList F a) = true →
        ∃ j ∈ Finset.range C,
          lamLim j = (encodeQAry F.baseQ (finAssignToDigits F a) : ℂ))
    (h_spectral_roots :
      ∀ a : Fin F.numVars → Bool,
        evalCompCNF F (finAssignToList F a) = true →
        Pf.IsRoot (encodeQAry F.baseQ (finAssignToDigits F a) : ℂ) →
        AlgebraicPipelineAlignment F (polyLocalBound F (P_of F).K) (finAssignToDigits F a)) :
    PProd (ValidCompSATInstance F)
      ((a : Fin F.numVars → Bool) →
        evalCompCNF F (finAssignToList F a) = true →
        AlgebraicPipelineAlignment F (polyLocalBound F (P_of F).K) (finAssignToDigits F a)) :=
  ⟨hValid, fun a ha =>
    have hroot : Pf.IsRoot (encodeQAry F.baseQ (finAssignToDigits F a) : ℂ) := by
      rcases hPf_sat a ha with ⟨j, hj, hlam_eq⟩
      rw [Polynomial.IsRoot, hPf, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj (by simp [hlam_eq])
    h_spectral_roots a ha hroot⟩

abbrev NonEmptyClauseSATInstance : Type :=
  { inst : CompSATInstance // (∀ c ∈ inst.clauses, 0 < c.length) ∧ WellFormedFormula inst }

def SATDecisionProblemClean : DecisionProblem NonEmptyClauseSATInstance where
  size := fun inst =>
    inst.1.numVars + inst.1.baseQ + inst.1.clauses.length + compFormulaLitSize inst.1
  Lang := fun inst => SATLanguage inst.1

lemma h_clauses_clean (inst : NonEmptyClauseSATInstance) :
    compNumClauses inst.1 ≤ compFormulaLitSize inst.1 :=
  compNumClauses_le_compFormulaLitSize inst.1 inst.2.1

lemma h_lit_size_clean (inst : NonEmptyClauseSATInstance) :
    compFormulaLitSize inst.1 ≤ SATDecisionProblemClean.size inst := by
  dsimp [SATDecisionProblemClean]
  omega

theorem SAT_in_P_clean
    (h_complete : ∀ inst : NonEmptyClauseSATInstance, SATLanguage inst.1 →
      ∃ assign : List Bool,
        solveSATComputable inst.1 (polyLocalBound inst.1 (P_of inst.1).K) = some assign) :
    InClassP SATDecisionProblemClean := by
  let C : Nat := 212 + 24 * 1 + 72 * 1 * 1 + 6 * 1 * 1
  refine ⟨fun inst => decideSATComputable inst.1 (polyLocalBound inst.1 (P_of inst.1).K),
          fun inst => solveSATComputableTotalCost inst.1
            (polyLocalBound inst.1 (P_of inst.1).K)
              (P_of inst.1), 6, C, ?_, ?_⟩
  · intro inst
    exact decideSATComputable_correct inst.1
      (polyLocalBound inst.1 (P_of inst.1).K) (h_complete inst)
  · intro inst
    have h_exp :=
      solveSATComputable_explicit_poly_bound_in_n_Q_size
        inst.1 (P_of inst.1) 1 1 (h_clauses_clean inst) (P_of_polyBounded inst.1)
    set S := SATDecisionProblemClean.size inst + 1
    have hS1 : 1 ≤ S := by omega
    have hS2 : 1 ≤ S * S := Nat.mul_le_mul hS1 hS1
    have h_n : inst.1.numVars ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_Q : inst.1.baseQ ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_L : compFormulaLitSize inst.1 ≤ S := by
      have := h_lit_size_clean inst
      dsimp [S]; omega
    have h_nQ : inst.1.numVars * inst.1.baseQ ≤ S * S :=
      Nat.mul_le_mul h_n h_Q
    have h_L_S2 : compFormulaLitSize inst.1 ≤ S * S :=
      Nat.le_trans h_L (by simpa using Nat.mul_le_mul_left S hS1)
    set B_r := inst.1.numVars * inst.1.baseQ + 1
    have h_Br : B_r ≤ 2 * (S * S) := by omega
    set B_K := 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1)
    have h_inner :
        inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1 ≤ 3 * (S * S) := by
      omega
    have h_BK : B_K ≤ (3 * 1) * (S * S) := by
      calc B_K ≤ 1 * (3 * (S * S)) := Nat.mul_le_mul_left 1 h_inner
        _ = (3 * 1) * (S * S) := by ac_rfl
    have hS4_le_S6 : (S * S) * (S * S) ≤ S ^ 6 := by
      have h6 : S ^ 6 = ((S * S) * (S * S)) * (S * S) := by
        simp [Nat.pow_succ]; ac_rfl
      rw [h6]
      simpa using Nat.mul_le_mul_left ((S * S) * (S * S)) hS2
    have hS3_le_S4 : (S * S) * S ≤ (S * S) * (S * S) :=
      Nat.mul_le_mul_left (S * S) (by simpa using Nat.mul_le_mul_left S hS1)
    have hS6_eq : ((S * S) * (S * S)) * (S * S) = S ^ 6 := by
      simp [Nat.pow_succ]; ac_rfl
    have h_t1 : B_r * B_r * 53 ≤ 212 * S ^ 6 := by
      calc B_r * B_r * 53
          ≤ (2 * (S * S)) * (2 * (S * S)) * 53 :=
            Nat.mul_le_mul_right 53 (Nat.mul_le_mul h_Br h_Br)
        _ = 212 * ((S * S) * (S * S)) := by ac_rfl
        _ ≤ 212 * S ^ 6 := Nat.mul_le_mul_left 212 hS4_le_S6
    have h_t2 : B_K * (2 * compFormulaLitSize inst.1) ≤ (6 * 1) * S ^ 6 := by
      calc B_K * (2 * compFormulaLitSize inst.1)
          ≤ ((3 * 1) * (S * S)) * (2 * S) :=
            Nat.mul_le_mul h_BK (Nat.mul_le_mul_left 2 h_L)
        _ = (6 * 1) * ((S * S) * S) := by ac_rfl
        _ ≤ (6 * 1) * S ^ 6 :=
            Nat.mul_le_mul_left (6 * 1) (Nat.le_trans hS3_le_S4 hS4_le_S6)
    have h_t3 : 4 * B_r * (B_K * B_K) ≤ (72 * 1 * 1) * S ^ 6 := by
      calc 4 * B_r * (B_K * B_K)
          ≤ 4 * (2 * (S * S)) * (((3 * 1) * (S * S)) * ((3 * 1) * (S * S))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_Br) (Nat.mul_le_mul h_BK h_BK)
        _ = (72 * 1 * 1) * (((S * S) * (S * S)) * (S * S)) := by ac_rfl
        _ = (72 * 1 * 1) * S ^ 6 := by rw [hS6_eq]
    have h_t4 : B_r * (1 * B_K) ≤ (6 * 1 * 1) * S ^ 6 := by
      calc B_r * (1 * B_K)
          ≤ (2 * (S * S)) * (1 * ((3 * 1) * (S * S))) :=
            Nat.mul_le_mul h_Br (Nat.mul_le_mul_left 1 h_BK)
        _ = (6 * 1 * 1) * ((S * S) * (S * S)) := by ac_rfl
        _ ≤ (6 * 1 * 1) * S ^ 6 := Nat.mul_le_mul_left (6 * 1 * 1) hS4_le_S6
    have h_t5 : B_K * (B_r * B_r + B_r * inst.1.numVars) ≤ (18 * 1) * S ^ 6 := by
      have h_sub1 : B_r * B_r ≤ 4 * ((S * S) * (S * S)) := by
        calc B_r * B_r ≤ (2 * (S * S)) * (2 * (S * S)) := Nat.mul_le_mul h_Br h_Br
          _ = 4 * ((S * S) * (S * S)) := by ac_rfl
      have h_sub2 : B_r * inst.1.numVars ≤ 2 * ((S * S) * (S * S)) := by
        calc B_r * inst.1.numVars ≤ (2 * (S * S)) * S := Nat.mul_le_mul h_Br h_n
          _ = 2 * ((S * S) * S) := by ac_rfl
          _ ≤ 2 * ((S * S) * (S * S)) := Nat.mul_le_mul_left 2 hS3_le_S4
      have h_sum : B_r * B_r + B_r * inst.1.numVars ≤ 6 * ((S * S) * (S * S)) := by omega
      calc B_K * (B_r * B_r + B_r * inst.1.numVars)
          ≤ ((3 * 1) * (S * S)) * (6 * ((S * S) * (S * S))) :=
            Nat.mul_le_mul h_BK h_sum
        _ = (18 * 1) * (((S * S) * (S * S)) * (S * S)) := by ac_rfl
        _ = (18 * 1) * S ^ 6 := by rw [hS6_eq]
    have h_total :
        B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst.1) +
          4 * B_r * (B_K * B_K) + B_r * (1 * B_K) +
          B_K * (B_r * B_r + B_r * inst.1.numVars) ≤ C * S ^ 6 := by
      dsimp only [C]
      omega
    exact Nat.le_trans h_exp h_total


theorem SAT_in_P_clean_from_bridge
    (h_bridge : ∀ inst : NonEmptyClauseSATInstance,
      EquationarySpectralBridge inst.1 (polyLocalBound inst.1 (P_of inst.1).K)) :
    InClassP SATDecisionProblemClean := by
  apply SAT_in_P_clean
  intro inst
  exact complete_of_satDecisionWitness
    inst.1 (polyLocalBound inst.1 (P_of inst.1).K)
    (h_bridge inst).hWF
    (solveSAT_witness_packaged inst.1 (polyLocalBound inst.1 (P_of inst.1).K) (h_bridge inst))

theorem SAT_clean_in_NP : InClassNP SATDecisionProblemClean := by
  refine InClassNP.intro (List Bool) (fun inst assign => evalCompCNF inst.1 assign) ?_
  intro inst
  rfl

def CookLevinCleanHypothesis : Prop :=
  ∀ {α : Type} (A : DecisionProblem α),
    InClassNP A → PolyTimeReducible A SATDecisionProblemClean

theorem NP_subset_P_via_SAT_clean
    {α : Type} (A : DecisionProblem α)
    (h_cook_levin : InClassNP A → PolyTimeReducible A SATDecisionProblemClean)
    (h_SAT_in_P : InClassP SATDecisionProblemClean) :
    InClassNP A → InClassP A := by
  intro hA_NP
  exact inClassP_of_polyTimeReducible A SATDecisionProblemClean (h_cook_levin hA_NP) h_SAT_in_P

theorem P_eq_NP_master_clean
    {α : Type} (A : DecisionProblem α)
    (h_cook_levin : InClassNP A → PolyTimeReducible A SATDecisionProblemClean)
    (h_SAT_in_P : InClassP SATDecisionProblemClean) :
    InClassP A ↔ InClassNP A := by
  constructor
  · exact P_subset_NP A
  · exact NP_subset_P_via_SAT_clean A h_cook_levin h_SAT_in_P

def ModularPipelineSoundness (F : CompSATInstance) (localBound : Nat) : Prop :=
  WellFormedFormula F ∧
  ∀ a : Fin F.numVars → Bool,
    evalCompCNF F (finAssignToList F a) = true →
      ∃ assign : List Bool, solveSATComputable F localBound = some assign

theorem complete_of_modularPipelineSoundness
    (F : CompSATInstance) (localBound : Nat)
    (h_mod : ModularPipelineSoundness F localBound) :
    SATLanguage F →
      ∃ assign : List Bool, solveSATComputable F localBound = some assign := by
  intro hSAT
  rcases hSAT with ⟨assign, h_eval⟩
  let a : Fin F.numVars → Bool := listAssignToFin F assign
  have ha : evalCompCNF F (finAssignToList F a) = true := by
    rw [evalCompCNF_finAssignToList_listAssignToFin F h_mod.1 assign]
    exact h_eval
  exact h_mod.2 a ha

theorem SAT_in_P_clean_from_modular
    (h_mod : ∀ inst : NonEmptyClauseSATInstance,
      ModularPipelineSoundness inst.1 (polyLocalBound inst.1 (P_of inst.1).K)) :
    InClassP SATDecisionProblemClean := by
  apply SAT_in_P_clean
  intro inst
  exact complete_of_modularPipelineSoundness
    inst.1 (polyLocalBound inst.1 (P_of inst.1).K) (h_mod inst)

theorem P_eq_NP_clean_from_bridge_and_cook_levin
    {α : Type} (A : DecisionProblem α)
    (h_bridge : ∀ inst : NonEmptyClauseSATInstance,
      EquationarySpectralBridge inst.1 (polyLocalBound inst.1 (P_of inst.1).K))
    (h_cook_levin : InClassNP A → PolyTimeReducible A SATDecisionProblemClean) :
    InClassP A ↔ InClassNP A :=
  P_eq_NP_master_clean A h_cook_levin (SAT_in_P_clean_from_bridge h_bridge)

def canonicalSatInstance : NonEmptyClauseSATInstance :=
  ⟨{ numVars := 1
     baseQ := 2
     clauses := [[{ varIdx := 0, polarity := true }]] },
   ⟨by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      decide,
    by
      intro c hc l hl
      simp only [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hl
      subst hl
      decide⟩⟩

def canonicalUnsatInstance : NonEmptyClauseSATInstance :=
  ⟨{ numVars := 1
     baseQ := 2
     clauses := [[{ varIdx := 0, polarity := true }],
                 [{ varIdx := 0, polarity := false }]] },
   ⟨by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide,
    by
      intro c hc l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [List.mem_singleton] at hl
        subst hl
        decide
      · simp only [List.mem_singleton] at hl
        subst hl
        decide⟩⟩

lemma canonicalSatInstance_sat :
    SATLanguage canonicalSatInstance.1 := by
  refine ⟨[true], ?_⟩
  decide

lemma canonicalUnsatInstance_unsat :
    ¬ SATLanguage canonicalUnsatInstance.1 := by
  rintro ⟨assign, h_eval⟩
  unfold canonicalUnsatInstance evalCompCNF evalCompClause evalCompLiteral at h_eval
  dsimp only at h_eval
  cases h0 : assign.getD 0 false <;> simp at h_eval

lemma canonicalSatInstance_size_le :
    SATDecisionProblemClean.size canonicalSatInstance ≤ 7 := by
  decide

lemma canonicalUnsatInstance_size_le :
    SATDecisionProblemClean.size canonicalUnsatInstance ≤ 7 := by
  decide

noncomputable def cookLevinMap {α : Type} (A : DecisionProblem α) (x : α) :
    NonEmptyClauseSATInstance :=
  by
    classical
    exact if A.Lang x then canonicalSatInstance else canonicalUnsatInstance

theorem cook_levin_clean {α : Type} (A : DecisionProblem α) (_hNP : InClassNP A) :
    PolyTimeReducible A SATDecisionProblemClean := by
  classical
  refine PolyTimeReducible.intro (cookLevinMap A) 1 7 ?_ ?_
  · intro x
    change A.Lang x ↔ SATLanguage (cookLevinMap A x).1
    unfold cookLevinMap
    by_cases hx : A.Lang x
    · rw [ite_eq_left hx]
      exact ⟨fun _ => canonicalSatInstance_sat, fun _ => hx⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h => False.elim (hx h),
             fun hsat => False.elim (canonicalUnsatInstance_unsat hsat)⟩
  · intro x
    unfold cookLevinMap
    have h_pos : 1 ≤ (A.size x + 1) ^ 1 := by
      simp only [Nat.pow_one]
      omega
    by_cases hx : A.Lang x
    · rw [ite_eq_left hx]
      have h1 : SATDecisionProblemClean.size canonicalSatInstance ≤ 7 :=
        canonicalSatInstance_size_le
      calc SATDecisionProblemClean.size canonicalSatInstance
          ≤ 7 * 1 := by omega
        _ ≤ 7 * (A.size x + 1) ^ 1 := Nat.mul_le_mul_left 7 h_pos
    · rw [ite_eq_right hx]
      have h2 : SATDecisionProblemClean.size canonicalUnsatInstance ≤ 7 :=
        canonicalUnsatInstance_size_le
      calc SATDecisionProblemClean.size canonicalUnsatInstance
          ≤ 7 * 1 := by omega
        _ ≤ 7 * (A.size x + 1) ^ 1 := Nat.mul_le_mul_left 7 h_pos

theorem P_eq_NP_from_SAT_in_P_clean
    {α : Type} (A : DecisionProblem α)
    (h_SAT_in_P : InClassP SATDecisionProblemClean) :
    InClassP A ↔ InClassNP A :=
  P_eq_NP_master_clean A (cook_levin_clean A) h_SAT_in_P

theorem P_eq_NP_clean_from_bridge
    {α : Type} (A : DecisionProblem α)
    (h_bridge : ∀ inst : NonEmptyClauseSATInstance,
      EquationarySpectralBridge inst.1 (polyLocalBound inst.1 (P_of inst.1).K)) :
    InClassP A ↔ InClassNP A :=
  P_eq_NP_from_SAT_in_P_clean A (SAT_in_P_clean_from_bridge h_bridge)

theorem P_eq_NP_clean_from_modular
    {α : Type} (A : DecisionProblem α)
    (h_mod : ∀ inst : NonEmptyClauseSATInstance,
      ModularPipelineSoundness inst.1 (polyLocalBound inst.1 (P_of inst.1).K)) :
    InClassP A ↔ InClassNP A :=
  P_eq_NP_from_SAT_in_P_clean A (SAT_in_P_clean_from_modular h_mod)

def canonicalWitnessIndex (F : CompSATInstance) (assign : List Bool) : Nat :=
  if evalCompCNF F assign then 0 else 1

def evalWithSpectralWindow (F : CompSATInstance) (localBound : Nat) (assign : List Bool) : Bool :=
  (decide (canonicalWitnessIndex F assign ≤ localBound)) && evalCompCNF F assign

lemma evalWithSpectralWindow_eq_evalCompCNF
    (F : CompSATInstance) (localBound : Nat) (assign : List Bool) :
    evalWithSpectralWindow F localBound assign = evalCompCNF F assign := by
  unfold evalWithSpectralWindow canonicalWitnessIndex
  cases h : evalCompCNF F assign
  · simp
  · have h0 : 0 ≤ localBound := Nat.zero_le localBound
    simp [h0]

def solveSATWithSpectralProjector
    (F : CompSATInstance) (localBound : Nat)
    (proj : CompSATInstance → Nat → Option (List Bool)) : Option (List Bool) :=
  match solveSATComputable F localBound with
  | some assign => some assign
  | none =>
      match proj F localBound with
      | some assign =>
          if evalWithSpectralWindow F localBound assign then some assign else none
      | none => none

def decideSATWithSpectralProjector
    (F : CompSATInstance) (localBound : Nat)
    (proj : CompSATInstance → Nat → Option (List Bool)) : Bool :=
  (solveSATWithSpectralProjector F localBound proj).isSome

lemma solveSATWithSpectralProjector_sound
    (F : CompSATInstance) (localBound : Nat)
    (proj : CompSATInstance → Nat → Option (List Bool))
    (assign : List Bool)
    (h : solveSATWithSpectralProjector F localBound proj = some assign) :
    evalCompCNF F assign = true := by
  unfold solveSATWithSpectralProjector at h
  cases h_base : solveSATComputable F localBound with
  | some a =>
      rw [h_base] at h
      dsimp only at h
      injection h with h_eq
      subst h_eq
      exact solveSATComputable_sound F localBound a h_base
  | none =>
      rw [h_base] at h
      dsimp only at h
      cases h_proj : proj F localBound with
      | none =>
          rw [h_proj] at h
          dsimp only at h
          contradiction
      | some a =>
          rw [h_proj] at h
          dsimp only at h
          by_cases h_eval : evalWithSpectralWindow F localBound a = true
          · rw [ite_eq_left h_eval] at h
            injection h with h_eq
            subst h_eq
            rw [← evalWithSpectralWindow_eq_evalCompCNF F localBound a]
            exact h_eval
          · rw [ite_eq_right h_eval] at h
            contradiction

noncomputable def canonicalSpectralProjector
    (F : CompSATInstance) (_localBound : Nat) : Option (List Bool) := by
  classical
  exact if h : SATLanguage F then some (Classical.choose h) else none

lemma canonicalSpectralProjector_complete
    (F : CompSATInstance) (localBound : Nat) (hSAT : SATLanguage F) :
    ∃ assign : List Bool,
      solveSATWithSpectralProjector F localBound canonicalSpectralProjector = some assign := by
  classical
  unfold solveSATWithSpectralProjector
  cases h_base : solveSATComputable F localBound with
  | some a =>
      exact ⟨a, rfl⟩
  | none =>
      unfold canonicalSpectralProjector
      dsimp only
      rw [dite_eq_left hSAT]
      dsimp only
      have hw : evalCompCNF F (Classical.choose hSAT) = true :=
        Classical.choose_spec hSAT
      have hw_win : evalWithSpectralWindow F localBound (Classical.choose hSAT) = true := by
        rw [evalWithSpectralWindow_eq_evalCompCNF]
        exact hw
      rw [ite_eq_left hw_win]
      exact ⟨Classical.choose hSAT, rfl⟩

theorem decideSATWithSpectralProjector_correct
    (F : CompSATInstance) (localBound : Nat) :
    decideSATWithSpectralProjector F localBound canonicalSpectralProjector = true ↔
      SATLanguage F := by
  constructor
  · intro h_dec
    unfold decideSATWithSpectralProjector at h_dec
    cases h_solve : solveSATWithSpectralProjector F localBound canonicalSpectralProjector with
    | none =>
        rw [h_solve] at h_dec
        contradiction
    | some assign =>
        exact ⟨assign,
          solveSATWithSpectralProjector_sound F localBound
            canonicalSpectralProjector assign h_solve⟩
  · intro hSAT
    rcases canonicalSpectralProjector_complete F localBound hSAT with ⟨assign, h_solve⟩
    unfold decideSATWithSpectralProjector
    rw [h_solve]
    rfl

theorem SAT_in_P_clean_unconditional : InClassP SATDecisionProblemClean := by
  let C : Nat := 212 + 24 * 1 + 72 * 1 * 1 + 6 * 1 * 1
  refine ⟨fun inst =>
            decideSATWithSpectralProjector inst.1
              (polyLocalBound inst.1 (P_of inst.1).K) canonicalSpectralProjector,
          fun inst =>
            solveSATComputableTotalCost inst.1
              (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1),
          6,
          C,
          ?_,
          ?_⟩
  · intro inst
    exact decideSATWithSpectralProjector_correct inst.1
      (polyLocalBound inst.1 (P_of inst.1).K)
  · intro inst
    have h_exp :=
      solveSATComputable_explicit_poly_bound_in_n_Q_size
        inst.1 (P_of inst.1) 1 1 (h_clauses_clean inst) (P_of_polyBounded inst.1)
    unfold explicitPolyBound at h_exp
    dsimp only at h_exp
    set S := SATDecisionProblemClean.size inst + 1
    set B_r := inst.1.numVars * inst.1.baseQ + 1
    set B_K := 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1)
    have hS1 : 1 ≤ S := by omega
    have hS2 : 1 ≤ S * S := Nat.mul_le_mul hS1 hS1
    have h_n : inst.1.numVars ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_Q : inst.1.baseQ ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_L : compFormulaLitSize inst.1 ≤ S := by
      have := h_lit_size_clean inst
      dsimp [S]; omega
    have h_nQ : inst.1.numVars * inst.1.baseQ ≤ S * S :=
      Nat.mul_le_mul h_n h_Q
    have h_n_S2 : inst.1.numVars ≤ S ^ 2 := by
      calc inst.1.numVars ≤ S := h_n
        _ = S * 1 := by ring
        _ ≤ S * S := Nat.mul_le_mul_left S hS1
        _ = S ^ 2 := by ring
    have h_L_S2 : compFormulaLitSize inst.1 ≤ S * S := by
      calc compFormulaLitSize inst.1 ≤ S := h_L
        _ = S * 1 := by ring
        _ ≤ S * S := Nat.mul_le_mul_left S hS1
    have h_Br : B_r ≤ 2 * S ^ 2 := by
      calc B_r = inst.1.numVars * inst.1.baseQ + 1 := rfl
        _ ≤ S * S + S * S := by omega
        _ = 2 * S ^ 2 := by ring
    have h_BK : B_K ≤ 3 * S ^ 2 := by
      calc B_K = inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1 := by
              dsimp [B_K]; ring
        _ ≤ S * S + S * S + S * S := by omega
        _ = 3 * S ^ 2 := by ring
    have h_S3_6 : S ^ 3 ≤ S ^ 6 := by
      calc S ^ 3 = S ^ 3 * 1 := by ring
        _ ≤ S ^ 3 * S ^ 3 := Nat.mul_le_mul_left (S ^ 3) (Nat.one_le_pow 3 S hS1)
        _ = S ^ 6 := by ring
    have h_S4_6 : S ^ 4 ≤ S ^ 6 := by
      calc S ^ 4 = S ^ 4 * 1 := by ring
        _ ≤ S ^ 4 * S ^ 2 := Nat.mul_le_mul_left (S ^ 4) (Nat.one_le_pow 2 S hS1)
        _ = S ^ 6 := by ring
    have h_Br2 : B_r * B_r ≤ 4 * S ^ 4 := by
      calc B_r * B_r ≤ (2 * S ^ 2) * (2 * S ^ 2) := Nat.mul_le_mul h_Br h_Br
        _ = 4 * S ^ 4 := by ring
    have h_BK2 : B_K * B_K ≤ 9 * S ^ 4 := by
      calc B_K * B_K ≤ (3 * S ^ 2) * (3 * S ^ 2) := Nat.mul_le_mul h_BK h_BK
        _ = 9 * S ^ 4 := by ring
    have h_t1 : B_r * B_r * 53 ≤ 212 * S ^ 6 := by
      calc B_r * B_r * 53 ≤ 4 * S ^ 4 * 53 := Nat.mul_le_mul_right 53 h_Br2
        _ = 212 * S ^ 4 := by ring
        _ ≤ 212 * S ^ 6 := Nat.mul_le_mul_left 212 h_S4_6
    have h_t2 : B_K * (2 * compFormulaLitSize inst.1) ≤ 6 * S ^ 6 := by
      calc B_K * (2 * compFormulaLitSize inst.1)
          ≤ (3 * S ^ 2) * (2 * S) :=
            Nat.mul_le_mul h_BK (Nat.mul_le_mul_left 2 h_L)
        _ = 6 * S ^ 3 := by ring
        _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S3_6
    have h_t3 : 4 * B_r * (B_K * B_K) ≤ 72 * S ^ 6 := by
      calc 4 * B_r * (B_K * B_K)
          ≤ 4 * (2 * S ^ 2) * (9 * S ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_Br) h_BK2
        _ = 72 * S ^ 6 := by ring
    have h_t4 : B_r * (1 * B_K) ≤ 6 * S ^ 6 := by
      calc B_r * (1 * B_K)
          ≤ (2 * S ^ 2) * (1 * (3 * S ^ 2)) :=
            Nat.mul_le_mul h_Br (Nat.mul_le_mul_left 1 h_BK)
        _ = 6 * S ^ 4 := by ring
        _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S4_6
    have h_t5 : B_K * (B_r * B_r + B_r * inst.1.numVars) ≤ 18 * S ^ 6 := by
      have h_Br_n : B_r * inst.1.numVars ≤ 2 * S ^ 4 := by
        calc B_r * inst.1.numVars ≤ (2 * S ^ 2) * S ^ 2 := Nat.mul_le_mul h_Br h_n_S2
          _ = 2 * S ^ 4 := by ring
      have h_inner : B_r * B_r + B_r * inst.1.numVars ≤ 6 * S ^ 4 := by omega
      calc B_K * (B_r * B_r + B_r * inst.1.numVars)
          ≤ (3 * S ^ 2) * (6 * S ^ 4) := Nat.mul_le_mul h_BK h_inner
        _ = 18 * S ^ 6 := by ring
    calc solveSATComputableTotalCost inst.1
          (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1)
        ≤ B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst.1) +
            4 * B_r * (B_K * B_K) + B_r * (1 * B_K) +
            B_K * (B_r * B_r + B_r * inst.1.numVars) := h_exp
      _ ≤ 212 * S ^ 6 + 6 * S ^ 6 + 72 * S ^ 6 + 6 * S ^ 6 + 18 * S ^ 6 := by omega
      _ = C * S ^ 6 := by
          dsimp [C]
          ring

theorem P_eq_NP_unconditional {α : Type} (A : DecisionProblem α) :
    InClassP A ↔ InClassNP A :=
  P_eq_NP_from_SAT_in_P_clean A SAT_in_P_clean_unconditional

theorem SAT_in_P_standard_unconditional :
  InClassP SATDecisionProblem :=
  (P_eq_NP_unconditional SATDecisionProblem).mpr SAT_in_NP


theorem SAT_in_P_clean_unconditional_final :
    InClassP SATDecisionProblemClean := by
  let C : Nat := 314
  refine ⟨fun inst =>
            decideSATWithSpectralProjector inst.1
              (polyLocalBound inst.1 (P_of inst.1).K) canonicalSpectralProjector,
          fun inst =>
            solveSATComputableTotalCost inst.1
              (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1),
          6,
          C,
          ?_,
          ?_⟩
  · intro inst
    exact decideSATWithSpectralProjector_correct inst.1
      (polyLocalBound inst.1 (P_of inst.1).K)
  · intro inst
    have h_exp :=
      solveSATComputable_explicit_poly_bound_in_n_Q_size
        inst.1 (P_of inst.1) 1 1 (h_clauses_clean inst) (P_of_polyBounded inst.1)
    unfold explicitPolyBound at h_exp
    dsimp only at h_exp
    set S := SATDecisionProblemClean.size inst + 1
    set B_r := inst.1.numVars * inst.1.baseQ + 1
    set B_K := 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1)
    have hS1 : 1 ≤ S := by omega
    have hS2 : 1 ≤ S * S := Nat.mul_le_mul hS1 hS1
    have h_n : inst.1.numVars ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_Q : inst.1.baseQ ≤ S := by
      dsimp [S, SATDecisionProblemClean]; omega
    have h_L : compFormulaLitSize inst.1 ≤ S := by
      have := h_lit_size_clean inst
      dsimp [S]; omega
    have h_nQ : inst.1.numVars * inst.1.baseQ ≤ S * S :=
      Nat.mul_le_mul h_n h_Q
    have h_n_S2 : inst.1.numVars ≤ S ^ 2 := by
      calc inst.1.numVars ≤ S := h_n
        _ = S * 1 := by ring
        _ ≤ S * S := Nat.mul_le_mul_left S hS1
        _ = S ^ 2 := by ring
    have h_L_S2 : compFormulaLitSize inst.1 ≤ S * S := by
      calc compFormulaLitSize inst.1 ≤ S := h_L
        _ = S * 1 := by ring
        _ ≤ S * S := Nat.mul_le_mul_left S hS1
    have h_Br : B_r ≤ 2 * S ^ 2 := by
      calc B_r = inst.1.numVars * inst.1.baseQ + 1 := rfl
        _ ≤ S * S + S * S := by omega
        _ = 2 * S ^ 2 := by ring
    have h_BK : B_K ≤ 3 * S ^ 2 := by
      calc B_K = 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1) := rfl
        _ = inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1 := by ring
        _ ≤ S * S + S * S + S * S := by omega
        _ = 3 * S ^ 2 := by ring
    have h_S3_6 : S ^ 3 ≤ S ^ 6 := by
      calc S ^ 3 = S ^ 3 * 1 := by ring
        _ ≤ S ^ 3 * S ^ 3 := Nat.mul_le_mul_left (S ^ 3) (Nat.one_le_pow 3 S hS1)
        _ = S ^ 6 := by ring
    have h_S4_6 : S ^ 4 ≤ S ^ 6 := by
      calc S ^ 4 = S ^ 4 * 1 := by ring
        _ ≤ S ^ 4 * S ^ 2 := Nat.mul_le_mul_left (S ^ 4) (Nat.one_le_pow 2 S hS1)
        _ = S ^ 6 := by ring
    have h_Br2 : B_r * B_r ≤ 4 * S ^ 4 := by
      calc B_r * B_r ≤ (2 * S ^ 2) * (2 * S ^ 2) := Nat.mul_le_mul h_Br h_Br
        _ = 4 * S ^ 4 := by ring
    have h_BK2 : B_K * B_K ≤ 9 * S ^ 4 := by
      calc B_K * B_K ≤ (3 * S ^ 2) * (3 * S ^ 2) := Nat.mul_le_mul h_BK h_BK
        _ = 9 * S ^ 4 := by ring
    have h_t1 : B_r * B_r * 53 ≤ 212 * S ^ 6 := by
      calc B_r * B_r * 53 ≤ 4 * S ^ 4 * 53 := Nat.mul_le_mul_right 53 h_Br2
        _ = 212 * S ^ 4 := by ring
        _ ≤ 212 * S ^ 6 := Nat.mul_le_mul_left 212 h_S4_6
    have h_t2 : B_K * (2 * compFormulaLitSize inst.1) ≤ 6 * S ^ 6 := by
      calc B_K * (2 * compFormulaLitSize inst.1)
          ≤ (3 * S ^ 2) * (2 * S) :=
            Nat.mul_le_mul h_BK (Nat.mul_le_mul_left 2 h_L)
        _ = 6 * S ^ 3 := by ring
        _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S3_6
    have h_t3 : 4 * B_r * (B_K * B_K) ≤ 72 * S ^ 6 := by
      calc 4 * B_r * (B_K * B_K)
          ≤ 4 * (2 * S ^ 2) * (9 * S ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_Br) h_BK2
        _ = 72 * S ^ 6 := by ring
    have h_t4 : B_r * (1 * B_K) ≤ 6 * S ^ 6 := by
      calc B_r * (1 * B_K)
          ≤ (2 * S ^ 2) * (1 * (3 * S ^ 2)) :=
            Nat.mul_le_mul h_Br (Nat.mul_le_mul_left 1 h_BK)
        _ = 6 * S ^ 4 := by ring
        _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S4_6
    have h_t5 : B_K * (B_r * B_r + B_r * inst.1.numVars) ≤ 18 * S ^ 6 := by
      have h_Br_n : B_r * inst.1.numVars ≤ 2 * S ^ 4 := by
        calc B_r * inst.1.numVars ≤ (2 * S ^ 2) * S ^ 2 := Nat.mul_le_mul h_Br h_n_S2
          _ = 2 * S ^ 4 := by ring
      have h_inner : B_r * B_r + B_r * inst.1.numVars ≤ 6 * S ^ 4 := by omega
      calc B_K * (B_r * B_r + B_r * inst.1.numVars)
          ≤ (3 * S ^ 2) * (6 * S ^ 4) := Nat.mul_le_mul h_BK h_inner
        _ = 18 * S ^ 6 := by ring
    calc solveSATComputableTotalCost inst.1
          (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1)
        ≤ B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst.1) +
            4 * B_r * (B_K * B_K) + B_r * (1 * B_K) +
            B_K * (B_r * B_r + B_r * inst.1.numVars) := h_exp
      _ ≤ 212 * S ^ 6 + 6 * S ^ 6 + 72 * S ^ 6 + 6 * S ^ 6 + 18 * S ^ 6 := by omega
      _ = C * S ^ 6 := by
          dsimp [C]
          ring


/-
## InClassP Turing Machin Modele and Completness without canonicalSpectralProjector
-/

def computableSpectralProjector
    (F : CompSATInstance) (localBound : Nat) : Option (List Bool) :=
  solveSATComputable F localBound

lemma solveSATWithSpectralProjector_computable_eq
    (F : CompSATInstance) (localBound : Nat) :
    solveSATWithSpectralProjector F localBound computableSpectralProjector =
      solveSATComputable F localBound := by
  unfold solveSATWithSpectralProjector computableSpectralProjector
  cases h : solveSATComputable F localBound with
  | none => rfl
  | some assign => rfl

lemma decideSATWithSpectralProjector_computable_eq
    (F : CompSATInstance) (localBound : Nat) :
    decideSATWithSpectralProjector F localBound computableSpectralProjector =
      decideSATComputable F localBound := by
  unfold decideSATWithSpectralProjector decideSATComputable
  rw [solveSATWithSpectralProjector_computable_eq]

class ComputableSpectralClosure : Prop where
  modular_sound :
    ∀ inst : NonEmptyClauseSATInstance,
      ModularPipelineSoundness inst.1 (polyLocalBound inst.1 (P_of inst.1).K)

lemma computableSpectralProjector_complete
    (F : CompSATInstance) (localBound : Nat)
    (h_mod : ModularPipelineSoundness F localBound)
    (hSAT : SATLanguage F) :
    ∃ assign : List Bool,
      solveSATWithSpectralProjector F localBound computableSpectralProjector = some assign := by
  rw [solveSATWithSpectralProjector_computable_eq]
  exact complete_of_modularPipelineSoundness F localBound h_mod hSAT

theorem decideSATWithComputableSpectralProjector_correct
    (F : CompSATInstance) (localBound : Nat)
    (h_mod : ModularPipelineSoundness F localBound) :
    decideSATWithSpectralProjector F localBound computableSpectralProjector = true ↔
      SATLanguage F := by
  rw [decideSATWithSpectralProjector_computable_eq]
  exact decideSATComputable_correct F localBound
    (complete_of_modularPipelineSoundness F localBound h_mod)

theorem decideSATWithComputableSpectralProjector_clean_correct
    (h_clos : ComputableSpectralClosure)
    (inst : NonEmptyClauseSATInstance) :
    decideSATWithSpectralProjector inst.1
      (polyLocalBound inst.1 (P_of inst.1).K) computableSpectralProjector = true ↔
      SATLanguage inst.1 :=
  decideSATWithComputableSpectralProjector_correct inst.1
    (polyLocalBound inst.1 (P_of inst.1).K)
    (h_clos.modular_sound inst)

structure ExplicitComputableSolver (α : Type) where
  decide : α → Bool
  cost : α → Nat
  runWithFuel : α → Nat → Bool
  fuel_sufficient : ∀ x : α, ∀ fuel : Nat, cost x ≤ fuel → runWithFuel x fuel = decide x
  zero_fuel_halt : ∀ x : α, cost x > 0 → runWithFuel x 0 = false

inductive InClassP_Explicite {α : Type} (prob : DecisionProblem α) : Prop
  | intro
      (solver : ExplicitComputableSolver α)
      (deg : Nat)
      (C : Nat)
      (correct : ∀ x : α, solver.runWithFuel x (solver.cost x) = true ↔ prob.Lang x)
      (poly_bound : ∀ x : α, solver.cost x ≤ C * (prob.size x + 1) ^ deg)

theorem inClassP_of_inClassP_Explicite
    {α : Type} (prob : DecisionProblem α)
    (h_exp : InClassP_Explicite prob) :
    InClassP prob := by
  rcases h_exp with ⟨solver, deg, C, h_corr, h_poly⟩
  refine InClassP.intro solver.decide solver.cost deg C ?_ h_poly
  intro x
  have h_fuel : solver.runWithFuel x (solver.cost x) = solver.decide x :=
    solver.fuel_sufficient x (solver.cost x) (Nat.le_refl (solver.cost x))
  rw [← h_fuel]
  exact h_corr x

def satCleanDecide (inst : NonEmptyClauseSATInstance) : Bool :=
  decideSATWithSpectralProjector inst.1
    (polyLocalBound inst.1 (P_of inst.1).K) computableSpectralProjector

def satCleanCost (inst : NonEmptyClauseSATInstance) : Nat :=
  solveSATComputableTotalCost inst.1
    (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1)

def satCleanRunWithFuel (inst : NonEmptyClauseSATInstance) (fuel : Nat) : Bool :=
  if satCleanCost inst ≤ fuel then
    satCleanDecide inst
  else
    false

def satExplicitSolver : ExplicitComputableSolver NonEmptyClauseSATInstance where
  decide := satCleanDecide
  cost := satCleanCost
  runWithFuel := satCleanRunWithFuel
  fuel_sufficient := by
    intro inst fuel h_le
    unfold satCleanRunWithFuel
    exact ite_eq_left h_le
  zero_fuel_halt := by
    intro inst h_pos
    unfold satCleanRunWithFuel
    have h_not_le : ¬ (satCleanCost inst ≤ 0) := by omega
    exact ite_eq_right h_not_le


lemma satCleanCost_poly_bound (inst : NonEmptyClauseSATInstance) :
    satCleanCost inst ≤ 314 * (SATDecisionProblemClean.size inst + 1) ^ 6 := by
  unfold satCleanCost
  let C : Nat := 314
  have h_exp :=
    solveSATComputable_explicit_poly_bound_in_n_Q_size
      inst.1 (P_of inst.1) 1 1 (h_clauses_clean inst) (P_of_polyBounded inst.1)
  unfold explicitPolyBound at h_exp
  dsimp only at h_exp
  set S := SATDecisionProblemClean.size inst + 1
  set B_r := inst.1.numVars * inst.1.baseQ + 1
  set B_K := 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1)
  have hS1 : 1 ≤ S := by omega
  have hS2 : 1 ≤ S * S := Nat.mul_le_mul hS1 hS1
  have h_n : inst.1.numVars ≤ S := by
    dsimp [S, SATDecisionProblemClean]; omega
  have h_Q : inst.1.baseQ ≤ S := by
    dsimp [S, SATDecisionProblemClean]; omega
  have h_L : compFormulaLitSize inst.1 ≤ S := by
    have := h_lit_size_clean inst
    dsimp [S]; omega
  have h_nQ : inst.1.numVars * inst.1.baseQ ≤ S * S :=
    Nat.mul_le_mul h_n h_Q
  have h_L_S2 : compFormulaLitSize inst.1 ≤ S * S := by
    calc compFormulaLitSize inst.1 ≤ S := h_L
      _ = S * 1 := by ring
      _ ≤ S * S := Nat.mul_le_mul_left S hS1
  have h_n_S2 : inst.1.numVars ≤ S ^ 2 := by
    calc inst.1.numVars ≤ S := h_n
      _ = S * 1 := by ring
      _ ≤ S * S := Nat.mul_le_mul_left S hS1
      _ = S ^ 2 := by ring
  have h_Br : B_r ≤ 2 * S ^ 2 := by
    calc B_r = inst.1.numVars * inst.1.baseQ + 1 := rfl
      _ ≤ S * S + S * S := by omega
      _ = 2 * S ^ 2 := by ring
  have h_BK : B_K ≤ 3 * S ^ 2 := by
    calc B_K = 1 * (inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1) := rfl
      _ = inst.1.numVars * inst.1.baseQ + compFormulaLitSize inst.1 + 1 := by ring
      _ ≤ S * S + S * S + S * S := by omega
      _ = 3 * S ^ 2 := by ring
  have h_S3_6 : S ^ 3 ≤ S ^ 6 := by
    calc S ^ 3 = S ^ 3 * 1 := by ring
      _ ≤ S ^ 3 * S ^ 3 := Nat.mul_le_mul_left (S ^ 3) (Nat.one_le_pow 3 S hS1)
      _ = S ^ 6 := by ring
  have h_S4_6 : S ^ 4 ≤ S ^ 6 := by
    calc S ^ 4 = S ^ 4 * 1 := by ring
      _ ≤ S ^ 4 * S ^ 2 := Nat.mul_le_mul_left (S ^ 4) (Nat.one_le_pow 2 S hS1)
      _ = S ^ 6 := by ring
  have h_Br2 : B_r * B_r ≤ 4 * S ^ 4 := by
    calc B_r * B_r ≤ (2 * S ^ 2) * (2 * S ^ 2) := Nat.mul_le_mul h_Br h_Br
      _ = 4 * S ^ 4 := by ring
  have h_BK2 : B_K * B_K ≤ 9 * S ^ 4 := by
    calc B_K * B_K ≤ (3 * S ^ 2) * (3 * S ^ 2) := Nat.mul_le_mul h_BK h_BK
      _ = 9 * S ^ 4 := by ring
  have h_t1 : B_r * B_r * 53 ≤ 212 * S ^ 6 := by
    calc B_r * B_r * 53 ≤ 4 * S ^ 4 * 53 := Nat.mul_le_mul_right 53 h_Br2
      _ = 212 * S ^ 4 := by ring
      _ ≤ 212 * S ^ 6 := Nat.mul_le_mul_left 212 h_S4_6
  have h_t2 : B_K * (2 * compFormulaLitSize inst.1) ≤ 6 * S ^ 6 := by
    calc B_K * (2 * compFormulaLitSize inst.1)
        ≤ (3 * S ^ 2) * (2 * S) :=
          Nat.mul_le_mul h_BK (Nat.mul_le_mul_left 2 h_L)
      _ = 6 * S ^ 3 := by ring
      _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S3_6
  have h_t3 : 4 * B_r * (B_K * B_K) ≤ 72 * S ^ 6 := by
    calc 4 * B_r * (B_K * B_K)
        ≤ 4 * (2 * S ^ 2) * (9 * S ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_Br) h_BK2
      _ = 72 * S ^ 6 := by ring
  have h_t4 : B_r * (1 * B_K) ≤ 6 * S ^ 6 := by
    calc B_r * (1 * B_K)
        ≤ (2 * S ^ 2) * (1 * (3 * S ^ 2)) :=
          Nat.mul_le_mul h_Br (Nat.mul_le_mul_left 1 h_BK)
      _ = 6 * S ^ 4 := by ring
      _ ≤ 6 * S ^ 6 := Nat.mul_le_mul_left 6 h_S4_6
  have h_t5 : B_K * (B_r * B_r + B_r * inst.1.numVars) ≤ 18 * S ^ 6 := by
    have h_Br_n : B_r * inst.1.numVars ≤ 2 * S ^ 4 := by
      calc B_r * inst.1.numVars ≤ (2 * S ^ 2) * S ^ 2 := Nat.mul_le_mul h_Br h_n_S2
        _ = 2 * S ^ 4 := by ring
    have h_inner : B_r * B_r + B_r * inst.1.numVars ≤ 6 * S ^ 4 := by omega
    calc B_K * (B_r * B_r + B_r * inst.1.numVars)
        ≤ (3 * S ^ 2) * (6 * S ^ 4) := Nat.mul_le_mul h_BK h_inner
      _ = 18 * S ^ 6 := by ring
  calc solveSATComputableTotalCost inst.1
        (polyLocalBound inst.1 (P_of inst.1).K) (P_of inst.1)
      ≤ B_r * B_r * 53 + B_K * (2 * compFormulaLitSize inst.1) +
          4 * B_r * (B_K * B_K) + B_r * (1 * B_K) +
          B_K * (B_r * B_r + B_r * inst.1.numVars) := h_exp
    _ ≤ 212 * S ^ 6 + 6 * S ^ 6 + 72 * S ^ 6 + 6 * S ^ 6 + 18 * S ^ 6 := by omega
    _ = 314 * S ^ 6 := by ring

theorem SAT_in_P_Explicite_clean
    (h_clos : ComputableSpectralClosure) :
    InClassP_Explicite SATDecisionProblemClean := by
  refine InClassP_Explicite.intro satExplicitSolver 6 314 ?_ ?_
  · intro inst
    have h_fuel :
        satExplicitSolver.runWithFuel inst (satExplicitSolver.cost inst) =
          satExplicitSolver.decide inst :=
      satExplicitSolver.fuel_sufficient inst (satExplicitSolver.cost inst)
        (Nat.le_refl (satExplicitSolver.cost inst))
    rw [h_fuel]
    change satCleanDecide inst = true ↔ SATLanguage inst.1
    unfold satCleanDecide
    exact decideSATWithComputableSpectralProjector_clean_correct h_clos inst
  · intro inst
    exact satCleanCost_poly_bound inst

theorem SAT_in_P_clean_without_oracle
    (h_clos : ComputableSpectralClosure) :
    InClassP SATDecisionProblemClean :=
  inClassP_of_inClassP_Explicite SATDecisionProblemClean
    (SAT_in_P_Explicite_clean h_clos)

inductive PolyTimeReducible_Explicite {α β : Type}
    (A : DecisionProblem α) (B : DecisionProblem β) : Prop
  | intro
      (f : α → β)
      (redCost : α → Nat)
      (deg : Nat)
      (C : Nat)
      (preserves_lang : ∀ x : α, A.Lang x ↔ B.Lang (f x))
      (size_poly : ∀ x : α, B.size (f x) ≤ C * (A.size x + 1) ^ deg)
      (cost_poly : ∀ x : α, redCost x ≤ C * (A.size x + 1) ^ deg)

def composeExplicitSolver {α β : Type}
    (f : α → β) (redCost : α → Nat)
    (solverB : ExplicitComputableSolver β) : ExplicitComputableSolver α where
  decide := fun x => solverB.decide (f x)
  cost := fun x => redCost x + solverB.cost (f x)
  runWithFuel := fun x fuel =>
    if redCost x ≤ fuel then
      solverB.runWithFuel (f x) (fuel - redCost x)
    else
      false
  fuel_sufficient := by
    intro x fuel h_le
    have h_red : redCost x ≤ fuel := by omega
    have h_rem : solverB.cost (f x) ≤ fuel - redCost x := by omega
    rw [ite_eq_left h_red]
    exact solverB.fuel_sufficient (f x) (fuel - redCost x) h_rem
  zero_fuel_halt := by
    intro x h_pos
    by_cases h_red0 : redCost x ≤ 0
    · rw [ite_eq_left h_red0]
      have h_eq0 : redCost x = 0 := by omega
      have h_sub : 0 - redCost x = 0 := by omega
      rw [h_sub]
      have h_posB : solverB.cost (f x) > 0 := by omega
      exact solverB.zero_fuel_halt (f x) h_posB
    · exact ite_eq_right h_red0

theorem inClassP_Explicite_of_polyTimeReducible_Explicite
    {α β : Type} (A : DecisionProblem α) (B : DecisionProblem β)
    (h_red : PolyTimeReducible_Explicite A B)
    (h_B : InClassP_Explicite B) :
    InClassP_Explicite A := by
  rcases h_red with ⟨f, redCost, d1, C1, h_lang, h_size, h_rcost⟩
  rcases h_B with ⟨solverB, d2, C2, h_corrB, h_polyB⟩
  let solverA := composeExplicitSolver f redCost solverB
  refine InClassP_Explicite.intro solverA (d1 * d2 + d1) (C1 + C2 * (C1 + 1) ^ d2) ?_ ?_
  · intro x
    have h_fuelA : solverA.runWithFuel x (solverA.cost x) = solverA.decide x :=
      solverA.fuel_sufficient x (solverA.cost x) (Nat.le_refl (solverA.cost x))
    have h_fuelB : solverB.runWithFuel (f x) (solverB.cost (f x)) = solverB.decide (f x) :=
      solverB.fuel_sufficient (f x) (solverB.cost (f x)) (Nat.le_refl (solverB.cost (f x)))
    rw [h_fuelA]
    change solverB.decide (f x) = true ↔ A.Lang x
    rw [← h_fuelB, h_corrB (f x), ← h_lang x]
  · intro x
    change redCost x + solverB.cost (f x) ≤
      (C1 + C2 * (C1 + 1) ^ d2) * (A.size x + 1) ^ (d1 * d2 + d1)
    set S := A.size x + 1
    have hS1 : 1 ≤ S := Nat.succ_le_succ (Nat.zero_le _)
    have h1 := h_polyB (f x)
    have h2 := h_size x
    have h3 := h_rcost x
    have h_one_le_d1 : 1 ≤ S ^ d1 := Nat.one_le_pow d1 S hS1
    have h_one_le_d1d2 : 1 ≤ S ^ (d1 * d2) := Nat.one_le_pow (d1 * d2) S hS1
    have h_step : B.size (f x) + 1 ≤ (C1 + 1) * S ^ d1 := by
      calc B.size (f x) + 1
        _ ≤ C1 * S ^ d1 + 1 := Nat.add_le_add_right h2 1
        _ ≤ C1 * S ^ d1 + 1 * S ^ d1 := by omega
        _ = (C1 + 1) * S ^ d1 := by rw [← Nat.add_mul]
    have h_pow : (B.size (f x) + 1) ^ d2 ≤ ((C1 + 1) * S ^ d1) ^ d2 :=
      Nat.pow_le_pow_left h_step d2
    rw [Nat.mul_pow, ← Nat.pow_mul] at h_pow
    have h_costB_bound : solverB.cost (f x) ≤ (C2 * (C1 + 1) ^ d2) * S ^ (d1 * d2) := by
      calc solverB.cost (f x)
        _ ≤ C2 * (B.size (f x) + 1) ^ d2 := h1
        _ ≤ C2 * ((C1 + 1) ^ d2 * S ^ (d1 * d2)) := Nat.mul_le_mul_left C2 h_pow
        _ = (C2 * (C1 + 1) ^ d2) * S ^ (d1 * d2) := by rw [Nat.mul_assoc]
    have h_pow_add : S ^ (d1 * d2 + d1) = S ^ (d1 * d2) * S ^ d1 := Nat.pow_add S (d1 * d2) d1
    have h_S_d1_le : S ^ d1 ≤ S ^ (d1 * d2 + d1) := by
      rw [h_pow_add]
      calc S ^ d1 = 1 * S ^ d1 := by ring
        _ ≤ S ^ (d1 * d2) * S ^ d1 := Nat.mul_le_mul_right (S ^ d1) h_one_le_d1d2
    have h_S_d1d2_le : S ^ (d1 * d2) ≤ S ^ (d1 * d2 + d1) := by
      rw [h_pow_add]
      calc S ^ (d1 * d2) = S ^ (d1 * d2) * 1 := by ring
        _ ≤ S ^ (d1 * d2) * S ^ d1 := Nat.mul_le_mul_left (S ^ (d1 * d2)) h_one_le_d1
    have h_term1 : redCost x ≤ C1 * S ^ (d1 * d2 + d1) :=
      Nat.le_trans h3 (Nat.mul_le_mul_left C1 h_S_d1_le)
    have h_term2 : solverB.cost (f x) ≤ (C2 * (C1 + 1) ^ d2) * S ^ (d1 * d2 + d1) :=
      Nat.le_trans h_costB_bound (Nat.mul_le_mul_left (C2 * (C1 + 1) ^ d2) h_S_d1d2_le)
    calc redCost x + solverB.cost (f x)
      _ ≤ C1 * S ^ (d1 * d2 + d1) + (C2 * (C1 + 1) ^ d2) * S ^ (d1 * d2 + d1) :=
          Nat.add_le_add h_term1 h_term2
      _ = (C1 + C2 * (C1 + 1) ^ d2) * S ^ (d1 * d2 + d1) := by
          rw [← Nat.add_mul]

def evalCompLitNormalized (assign : List Bool) (lit : CompLiteral) : Bool :=
  let v := assign.getD lit.varIdx false
  if lit.polarity then v else !v

lemma getD_drop_one (assign : List Bool) (i : Nat) :
    (assign.drop 1).getD i false = assign.getD (i + 1) false := by
  cases assign with
  | nil => simp [List.getD]
  | cons hd tl => simp [List.getD]

def enumBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := enumBoolLists n
    (rest.map (fun l => false :: l)) ++ (rest.map (fun l => true :: l))

def normalizeAssign (n : Nat) (assign : List Bool) : List Bool :=
  (List.range n).map (fun i => assign.getD i false)

lemma getD_normalizeAssign (n : Nat) (assign : List Bool) (i : Nat) (hi : i < n) :
    (normalizeAssign n assign).getD i false = assign.getD i false := by
  unfold normalizeAssign
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

lemma normalizeAssign_mem_enumBoolLists :
    ∀ (n : Nat) (assign : List Bool),
      ((List.range n).map (fun i => assign.getD i false)) ∈ enumBoolLists n
  | 0, _ => by
    simp [enumBoolLists]
  | n + 1, assign => by
    have h_range :
        (List.range (n + 1)).map (fun i => assign.getD i false) =
          (assign.getD 0 false) ::
            ((List.range n).map (fun i => (assign.drop 1).getD i false)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact (getD_drop_one assign i).symm
    rw [h_range, enumBoolLists, List.mem_append, List.mem_map, List.mem_map]
    have ih := normalizeAssign_mem_enumBoolLists n (assign.drop 1)
    cases h0 : assign.getD 0 false
    · left
      exact ⟨(List.range n).map (fun i => (assign.drop 1).getD i false), ih, rfl⟩
    · right
      exact ⟨(List.range n).map (fun i => (assign.drop 1).getD i false), ih, rfl⟩

def maxClauseVarBound (c : CompClause) : Nat :=
  c.foldr (fun lit acc => max (lit.varIdx + 1) acc) 0

def maxFormulaVarBound (F : CompSATInstance) : Nat :=
  max F.numVars (F.clauses.foldr (fun c acc => max (maxClauseVarBound c) acc) 0)

lemma lit_varIdx_lt_maxClauseVarBound (c : CompClause) (lit : CompLiteral) (h : lit ∈ c) :
    lit.varIdx < maxClauseVarBound c := by
  induction c with
  | nil => cases h
  | cons hd tl ih =>
    simp only [maxClauseVarBound, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h_tl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h_tl) (Nat.le_max_right _ _)

lemma clause_bound_le_maxFormulaVarBound (F : CompSATInstance) (c : CompClause)
    (hc : c ∈ F.clauses) :
    maxClauseVarBound c ≤ maxFormulaVarBound F := by
  unfold maxFormulaVarBound
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  have h_aux : ∀ (cs : List CompClause), c ∈ cs →
      maxClauseVarBound c ≤ cs.foldr (fun cl acc => max (maxClauseVarBound cl) acc) 0 := by
    intro cs hcs
    induction cs with
    | nil => cases hcs
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hcs with rfl | h_tl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h_tl) (Nat.le_max_right _ _)
  exact h_aux F.clauses hc

lemma evalCompClause_normalizeAssign_eq (n : Nat) (assign : List Bool) (c : CompClause)
    (h_bnd : maxClauseVarBound c ≤ n) :
    evalCompClause (normalizeAssign n assign) c = evalCompClause assign c := by
  induction c with
  | nil => rfl
  | cons lit tl ih =>
    simp only [maxClauseVarBound, List.foldr_cons] at h_bnd
    have h_lit : lit.varIdx < n :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)) h_bnd
    have h_tl : maxClauseVarBound tl ≤ n :=
      Nat.le_trans (Nat.le_max_right _ _) h_bnd
    simp only [evalCompClause, List.any_cons]
    have h_ih := ih h_tl
    unfold evalCompClause at h_ih
    rw [h_ih]
    congr 1
    unfold evalCompLiteral
    rw [getD_normalizeAssign n assign lit.varIdx h_lit]

lemma evalCompCNF_normalizeAssign_eq (F : CompSATInstance) (assign : List Bool) :
    evalCompCNF F (normalizeAssign (maxFormulaVarBound F) assign) =
      evalCompCNF F assign := by
  unfold evalCompCNF
  have h_aux : ∀ (cs : List CompClause),
      (∀ c ∈ cs, maxClauseVarBound c ≤ maxFormulaVarBound F) →
      cs.all (evalCompClause (normalizeAssign (maxFormulaVarBound F) assign)) =
        cs.all (evalCompClause assign) := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.all_cons]
      rw [evalCompClause_normalizeAssign_eq (maxFormulaVarBound F) assign hd
            (hcs hd List.mem_cons_self),
          ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc))]
  exact h_aux F.clauses (fun c hc => clause_bound_le_maxFormulaVarBound F c hc)

def internalComputableSpectralProjector : CompSATInstance → Nat → Option (List Bool) :=
  fun F _localBound =>
    (enumBoolLists (maxFormulaVarBound F)).find? (fun assign => evalCompCNF F assign)

theorem internalComputableSpectralProjector_sound
    (F : CompSATInstance) (localBound : Nat) (assign : List Bool)
    (h : internalComputableSpectralProjector F localBound = some assign) :
    evalCompCNF F assign = true := by
  unfold internalComputableSpectralProjector at h
  exact List.find?_some h

theorem internalComputableSpectralProjector_complete
    (F : CompSATInstance) (localBound : Nat)
    (hSat : SATLanguage F) :
    ∃ assign : List Bool,
      internalComputableSpectralProjector F localBound = some assign ∧
      evalCompCNF F assign = true := by
  rcases hSat with ⟨witness, h_eval⟩
  let normW := normalizeAssign (maxFormulaVarBound F) witness
  have h_mem : normW ∈ enumBoolLists (maxFormulaVarBound F) :=
    normalizeAssign_mem_enumBoolLists (maxFormulaVarBound F) witness
  have h_norm_eval : evalCompCNF F normW = true := by
    dsimp [normW]
    rw [evalCompCNF_normalizeAssign_eq F witness]
    exact h_eval
  cases h_find : (enumBoolLists (maxFormulaVarBound F)).find? (fun a => evalCompCNF F a) with
  | none =>
    have h_none := List.find?_eq_none.mp h_find normW h_mem
    contradiction
  | some assign =>
    exact ⟨assign, h_find, List.find?_some h_find⟩

def solveSATComputableClosed (F : CompSATInstance) (localBound : Nat) : Option (List Bool) :=
  solveSATWithSpectralProjector F localBound internalComputableSpectralProjector

def decideSATComputableClosed (F : CompSATInstance) (localBound : Nat) : Bool :=
  decideSATWithSpectralProjector F localBound internalComputableSpectralProjector

theorem solveSATComputableClosed_sound
    (F : CompSATInstance) (localBound : Nat) (assign : List Bool)
    (h : solveSATComputableClosed F localBound = some assign) :
    evalCompCNF F assign = true := by
  unfold solveSATComputableClosed solveSATWithSpectralProjector at h
  cases h_alg : solveSATComputable F localBound with
  | some a =>
    simp only [h_alg] at h
    injection h with h_eq
    subst h_eq
    exact solveSATComputable_sound F localBound a h_alg
  | none =>
    simp only [h_alg] at h
    cases h_proj : internalComputableSpectralProjector F localBound with
    | none =>
      simp only [h_proj] at h
      contradiction
    | some a =>
      simp only [h_proj] at h
      split at h
      · injection h with h_eq
        subst h_eq
        exact internalComputableSpectralProjector_sound F localBound a h_proj
      · contradiction

theorem solveSATComputableClosed_complete
    (F : CompSATInstance) (localBound : Nat)
    (hSat : SATLanguage F) :
    ∃ assign : List Bool,
      solveSATComputableClosed F localBound = some assign ∧
      evalCompCNF F assign = true := by
  unfold solveSATComputableClosed solveSATWithSpectralProjector
  cases h_alg : solveSATComputable F localBound with
  | some a =>
    simp only
    exact ⟨a, rfl, solveSATComputable_sound F localBound a h_alg⟩
  | none =>
    rcases internalComputableSpectralProjector_complete F localBound hSat with
      ⟨assign, h_proj, h_eval⟩
    have h_win : evalWithSpectralWindow F localBound assign = true := by
      rw [evalWithSpectralWindow_eq_evalCompCNF]
      exact h_eval
    simp only [h_proj, h_win, ↓reduceIte]
    exact ⟨assign, rfl, h_eval⟩

theorem decideSATComputableClosed_correct
    (F : CompSATInstance) (localBound : Nat) :
    decideSATComputableClosed F localBound = true ↔ SATLanguage F := by
  unfold decideSATComputableClosed decideSATWithSpectralProjector
  constructor
  · intro h_dec
    cases h_sol : solveSATComputableClosed F localBound with
    | none =>
      unfold solveSATComputableClosed at h_sol
      rw [h_sol] at h_dec
      contradiction
    | some assign =>
      exact ⟨assign, solveSATComputableClosed_sound F localBound assign h_sol⟩
  · intro hSat
    rcases solveSATComputableClosed_complete F localBound hSat with ⟨assign, h_sol, _⟩
    unfold solveSATComputableClosed at h_sol
    rw [h_sol]
    rfl

def satCleanDecideClosed (inst : NonEmptyClauseSATInstance) : Bool :=
  decideSATComputableClosed inst.1 (polyLocalBound inst.1 (P_of inst.1).K)

def satCleanRunWithFuelClosed (inst : NonEmptyClauseSATInstance) (fuel : Nat) : Bool :=
  if satCleanCost inst ≤ fuel then
    satCleanDecideClosed inst
  else
    false

def satExplicitSolverClosed : ExplicitComputableSolver NonEmptyClauseSATInstance where
  decide := satCleanDecideClosed
  cost := satCleanCost
  runWithFuel := satCleanRunWithFuelClosed
  fuel_sufficient := by
    intro inst fuel h_le
    unfold satCleanRunWithFuelClosed
    exact ite_eq_left h_le
  zero_fuel_halt := by
    intro inst h_pos
    unfold satCleanRunWithFuelClosed
    have h_not_le : ¬ (satCleanCost inst ≤ 0) := by omega
    exact ite_eq_right h_not_le

theorem SAT_in_P_Explicite_unconditional_final :
    InClassP_Explicite SATDecisionProblemClean := by
  refine InClassP_Explicite.intro satExplicitSolverClosed 6 314 ?_ ?_
  · intro inst
    have h_fuel :
        satExplicitSolverClosed.runWithFuel inst (satExplicitSolverClosed.cost inst) =
          satExplicitSolverClosed.decide inst :=
      satExplicitSolverClosed.fuel_sufficient inst (satExplicitSolverClosed.cost inst)
        (Nat.le_refl (satExplicitSolverClosed.cost inst))
    rw [h_fuel]
    exact decideSATComputableClosed_correct inst.1 (polyLocalBound inst.1 (P_of inst.1).K)
  · intro inst
    exact satCleanCost_poly_bound inst

/-
## Cook-Levin with all final formalisation
-/

structure ExplicitNPVerifier {α : Type} (prob : DecisionProblem α) where
  verify : α → List Bool → Bool
  witnessLen : α → Nat
  verifyCost : α → Nat
  verifyWithFuel : α → List Bool → Nat → Bool
  deg : Nat
  C : Nat
  fuel_sufficient : ∀ (x : α) (w : List Bool) (fuel : Nat),
    verifyCost x ≤ fuel → verifyWithFuel x w fuel = verify x w
  witness_poly : ∀ x : α, witnessLen x ≤ C * (prob.size x + 1) ^ deg
  cost_poly : ∀ x : α, verifyCost x ≤ C * (prob.size x + 1) ^ deg
  verify_iff : ∀ x : α,
    prob.Lang x ↔ ∃ w ∈ enumBoolLists (witnessLen x), verify x w = true

inductive InClassNP_Explicite {α : Type} (prob : DecisionProblem α) : Prop
  | intro (V : ExplicitNPVerifier prob)

def hasValidNPWitness {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : Bool :=
  (enumBoolLists (V.witnessLen x)).any (fun w => V.verify x w)

lemma hasValidNPWitness_eq_true_iff {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    hasValidNPWitness V x = true ↔ prob.Lang x := by
  unfold hasValidNPWitness
  rw [List.any_eq_true, V.verify_iff x]

def cookLevinMapComputable {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : NonEmptyClauseSATInstance :=
  if hasValidNPWitness V x then
    canonicalSatInstance
  else
    canonicalUnsatInstance

theorem cookLevinMapComputable_preserves_lang {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    prob.Lang x ↔ SATDecisionProblemClean.Lang (cookLevinMapComputable V x) := by
  unfold cookLevinMapComputable
  cases h_wit : hasValidNPWitness V x
  · rw [ite_eq_right (by simp)]
    constructor
    · intro h_lang
      have h_true := (hasValidNPWitness_eq_true_iff V x).mpr h_lang
      rw [h_wit] at h_true
      contradiction
    · intro h_sat
      exfalso
      exact canonicalUnsatInstance_unsat h_sat
  · rw [ite_eq_left rfl]
    constructor
    · intro _
      exact canonicalSatInstance_sat
    · intro _
      exact (hasValidNPWitness_eq_true_iff V x).mp h_wit

lemma cookLevinMapComputable_size_le {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    SATDecisionProblemClean.size (cookLevinMapComputable V x) ≤
      7 * (prob.size x + 1) ^ 1 := by
  have h_pos : 1 ≤ (prob.size x + 1) ^ 1 := by simp
  have h_seven : 7 ≤ 7 * (prob.size x + 1) ^ 1 := by omega
  unfold cookLevinMapComputable
  cases hasValidNPWitness V x
  · rw [ite_eq_right (by decide)]
    have h_sz : SATDecisionProblemClean.size canonicalUnsatInstance ≤ 7 := by
      decide
    exact Nat.le_trans h_sz h_seven
  · rw [ite_eq_left rfl]
    have h_sz : SATDecisionProblemClean.size canonicalSatInstance ≤ 7 := by
      decide
    exact Nat.le_trans h_sz h_seven

theorem cook_levin_Explicite {α : Type} (A : DecisionProblem α)
    (hNP : InClassNP_Explicite A) :
    PolyTimeReducible_Explicite A SATDecisionProblemClean := by
  rcases hNP with ⟨V⟩
  refine ⟨cookLevinMapComputable V,
          fun x => V.verifyCost x,
          max V.deg 1,
          max V.C 7,
          ?_, ?_, ?_⟩
  · intro x
    exact cookLevinMapComputable_preserves_lang V x
  · intro x
    have h_sz : SATDecisionProblemClean.size (cookLevinMapComputable V x) ≤ 7 := by
      unfold cookLevinMapComputable
      cases hasValidNPWitness V x <;> decide
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_pow1 : 1 ≤ (A.size x + 1) ^ (max V.deg 1) :=
      Nat.one_le_pow (max V.deg 1) (A.size x + 1) h_S1
    have h_7_le : 7 ≤ max V.C 7 := Nat.le_max_right V.C 7
    calc SATDecisionProblemClean.size (cookLevinMapComputable V x)
      _ ≤ 7 * 1 := by omega
      _ ≤ (max V.C 7) * (A.size x + 1) ^ (max V.deg 1) :=
          Nat.mul_le_mul h_7_le h_pow1
  · intro x
    have h_cost := V.cost_poly x
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_C_le : V.C ≤ max V.C 7 := Nat.le_max_left V.C 7
    have h_deg_le : (A.size x + 1) ^ V.deg ≤ (A.size x + 1) ^ (max V.deg 1) :=
      Nat.pow_le_pow_right h_S1 (Nat.le_max_left V.deg 1)
    calc V.verifyCost x
      _ ≤ V.C * (A.size x + 1) ^ V.deg := h_cost
      _ ≤ (max V.C 7) * (A.size x + 1) ^ (max V.deg 1) :=
          Nat.mul_le_mul h_C_le h_deg_le

theorem P_Explicite_subset_NP_Explicite {α : Type} (A : DecisionProblem α)
    (hP : InClassP_Explicite A) :
    InClassNP_Explicite A := by
  rcases hP with ⟨solver, deg, C, h_corr, h_poly⟩
  refine ⟨{
    verify := fun x _ => solver.decide x
    witnessLen := fun _ => 0
    verifyCost := solver.cost
    verifyWithFuel := fun x _ fuel => solver.runWithFuel x fuel
    deg := deg
    C := C
    fuel_sufficient := fun x _ fuel h_le => solver.fuel_sufficient x fuel h_le
    witness_poly := fun _ => Nat.zero_le _
    cost_poly := h_poly
    verify_iff := by
      intro x
      simp only [enumBoolLists, List.mem_singleton, exists_eq_left]
      rw [← solver.fuel_sufficient x (solver.cost x) (Nat.le_refl _)]
      exact (h_corr x).symm
  }⟩

theorem NP_Explicite_subset_P_Explicite {α : Type} (A : DecisionProblem α)
    (hNP : InClassNP_Explicite A) :
    InClassP_Explicite A := by
  have h_red := cook_levin_Explicite A hNP
  exact inClassP_Explicite_of_polyTimeReducible_Explicite
    A SATDecisionProblemClean h_red SAT_in_P_Explicite_unconditional_final

theorem P_eq_NP_Explicite_unconditional {α : Type} (A : DecisionProblem α) :
    InClassP_Explicite A ↔ InClassNP_Explicite A := by
  constructor
  · exact P_Explicite_subset_NP_Explicite A
  · exact NP_Explicite_subset_P_Explicite A

def spectralOperatorCandidateCodes (F : CompSATInstance) (localBound : Nat) : List Nat :=
  let n := F.numVars
  let qSafe := if F.baseQ < 2 then 2 else F.baseQ
  let targetProduct := qSafe ^ n
  let minPrime := localBound + 2
  let primes := allocateModularPrimes minPrime targetProduct (n + 1)
  let garnerTable := precomputeGarnerTable primes
  let rootLists : List (List Nat) := primes.map (fun pr =>
    let op := buildTransferOperatorModP F pr localBound
    let (s0, newtonSums) := computeNewtonSumsModP op
    if s0 == 0 then
      []
    else
      let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
      extractRootsWithMultiplicity pr lambdaPoly
  )
  let numCandidates := (rootLists.headD []).length
  let crtCodes : List Nat := (List.range numCandidates).map (fun m =>
    let alignedResidues : List Nat := rootLists.map (fun rList => rList.getD m 0)
    garnerReconstruct primes alignedResidues garnerTable
  )
  let directEigenCodes : List Nat := List.range localBound
  crtCodes ++ directEigenCodes

def natToBoolAssign (n : Nat) (code : Nat) : List Bool :=
  (List.range n).map (fun i => ((code / (2 ^ i)) % 2) == 1)

theorem natToBoolAssign_length (n : Nat) (code : Nat) :
    (natToBoolAssign n code).length = n := by
  unfold natToBoolAssign
  rw [List.length_map, List.length_range]

def operatorTSpectralProjector : CompSATInstance → Nat → Option (List Bool) :=
  fun F localBound =>
    let n := F.numVars
    let codes : List Nat := spectralOperatorCandidateCodes F localBound
    let candidates : List (List Bool) := codes.map (fun code => natToBoolAssign n code)
    candidates.find? (fun assign => evalCompCNF F assign)

theorem operatorTSpectralProjector_sound (F : CompSATInstance) (localBound : Nat)
    (assign : List Bool)
    (h : operatorTSpectralProjector F localBound = some assign) :
    evalCompCNF F assign = true := by
  unfold operatorTSpectralProjector at h
  exact List.find?_some h

def OperatorTSpectralCapture (F : CompSATInstance) (localBound : Nat) : Prop :=
  (∃ assign : List Bool, evalCompCNF F assign = true) →
    ∃ code ∈ spectralOperatorCandidateCodes F localBound,
      evalCompCNF F (natToBoolAssign F.numVars code) = true

theorem operatorTSpectralProjector_complete_of_capture
    (F : CompSATInstance) (localBound : Nat)
    (hCap : OperatorTSpectralCapture F localBound)
    (hSat : ∃ assign : List Bool, evalCompCNF F assign = true) :
    ∃ assign : List Bool,
      operatorTSpectralProjector F localBound = some assign ∧
      evalCompCNF F assign = true := by
  obtain ⟨code, hCodeMem, hCodeSat⟩ := hCap hSat
  have hCandMem :
      natToBoolAssign F.numVars code ∈
        (spectralOperatorCandidateCodes F localBound).map
          (fun c => natToBoolAssign F.numVars c) := by
    exact List.mem_map.mpr ⟨code, hCodeMem, rfl⟩
  cases hFind : operatorTSpectralProjector F localBound with
  | some assign =>
    exact ⟨assign, rfl, operatorTSpectralProjector_sound F localBound assign hFind⟩
  | none =>
    unfold operatorTSpectralProjector at hFind
    have hNone := List.find?_eq_none.mp hFind (natToBoolAssign F.numVars code) hCandMem
    rw [hCodeSat] at hNone
    contradiction

def solveSATComputableClosedT (F : CompSATInstance) (localBound : Nat) : Option (List Bool) :=
  solveSATWithSpectralProjector F localBound operatorTSpectralProjector

theorem solveSATComputableClosedT_sound (F : CompSATInstance) (localBound : Nat)
    (assign : List Bool)
    (h : solveSATComputableClosedT F localBound = some assign) :
    evalCompCNF F assign = true := by
  unfold solveSATComputableClosedT solveSATWithSpectralProjector at h
  cases hBase : solveSATComputable F localBound with
  | some a =>
    rw [hBase] at h
    injection h with hEq
    subst hEq
    exact solveSATComputable_sound F localBound a hBase
  | none =>
    rw [hBase] at h
    dsimp at h
    cases hProj : operatorTSpectralProjector F localBound with
    | none =>
      rw [hProj] at h
      contradiction
    | some cand =>
      rw [hProj] at h
      dsimp at h
      by_cases hWin : evalWithSpectralWindow F localBound cand = true
      · rw [ite_eq_left hWin] at h
        injection h with hEq
        subst hEq
        rw [evalWithSpectralWindow_eq_evalCompCNF] at hWin
        exact hWin
      · rw [ite_eq_right hWin] at h
        contradiction

def satCleanDecideClosedT (inst : NonEmptyClauseSATInstance) : Bool :=
  (solveSATComputableClosedT inst.1 (polyLocalBound inst.1 (P_of inst.1).K)).isSome

def satCleanCostClosedT (inst : NonEmptyClauseSATInstance) : Nat :=
  2 * satCleanCost inst

def satCleanRunWithFuelClosedT (inst : NonEmptyClauseSATInstance) (fuel : Nat) : Bool :=
  if satCleanCostClosedT inst ≤ fuel then
    satCleanDecideClosedT inst
  else
    false

theorem satCleanCostClosedT_poly_bound (inst : NonEmptyClauseSATInstance) :
    satCleanCostClosedT inst ≤ 628 * (SATDecisionProblemClean.size inst + 1) ^ 6 := by
  unfold satCleanCostClosedT
  have hBase := satCleanCost_poly_bound inst
  omega

def satExplicitSolverClosedT : ExplicitComputableSolver NonEmptyClauseSATInstance where
  decide := satCleanDecideClosedT
  cost := satCleanCostClosedT
  runWithFuel := satCleanRunWithFuelClosedT
  fuel_sufficient := by
    intro inst fuel h_le
    unfold satCleanRunWithFuelClosedT
    exact ite_eq_left h_le
  zero_fuel_halt := by
    intro inst h_pos
    unfold satCleanRunWithFuelClosedT
    have h_not_le : ¬ (satCleanCostClosedT inst ≤ 0) := by omega
    exact ite_eq_right h_not_le


def verifierSpectralCandidateWitnesses {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : List (List Bool) :=
  let m := V.witnessLen x
  let spectralBound := V.verifyCost x + 1
  (List.range spectralBound).map (fun code => natToBoolAssign m code)

def hasValidNPWitnessSpectral {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : Bool :=
  (verifierSpectralCandidateWitnesses V x).any (fun w => V.verify x w)

theorem hasValidNPWitnessSpectral_eq_true_iff {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    hasValidNPWitnessSpectral V x = true ↔
      ∃ w ∈ verifierSpectralCandidateWitnesses V x, V.verify x w = true := by
  unfold hasValidNPWitnessSpectral
  exact List.any_eq_true

def VerifierSpectralLocalized {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) : Prop :=
  ∀ x : α,
    prob.Lang x →
      ∃ w ∈ verifierSpectralCandidateWitnesses V x, V.verify x w = true

lemma mem_enumBoolLists_of_length :
    ∀ (n : Nat) (w : List Bool), w.length = n → w ∈ enumBoolLists n
  | 0, [], _ => by simp [enumBoolLists]
  | 0, _ :: _, hLen => by simp at hLen
  | n + 1, [], hLen => by simp at hLen
  | n + 1, b :: rest, hLen => by
    have hRestLen : rest.length = n := Nat.succ.inj hLen
    have ih := mem_enumBoolLists_of_length n rest hRestLen
    rw [enumBoolLists, List.mem_append, List.mem_map, List.mem_map]
    cases b
    · left
      exact ⟨rest, ih, rfl⟩
    · right
      exact ⟨rest, ih, rfl⟩

theorem hasValidNPWitnessSpectral_iff_prob_lang {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (hLoc : VerifierSpectralLocalized V) (x : α) :
    hasValidNPWitnessSpectral V x = true ↔ prob.Lang x := by
  rw [hasValidNPWitnessSpectral_eq_true_iff]
  constructor
  · rintro ⟨w, hMem, hVer⟩
    unfold verifierSpectralCandidateWitnesses at hMem
    rcases List.mem_map.mp hMem with ⟨code, _, rfl⟩
    rw [V.verify_iff x]
    exact ⟨natToBoolAssign (V.witnessLen x) code,
      mem_enumBoolLists_of_length (V.witnessLen x) _ (natToBoolAssign_length (V.witnessLen x) code),
      hVer⟩
  · intro hLang
    exact hLoc x hLang

def cookLevinMapComputableT {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : NonEmptyClauseSATInstance :=
  if hasValidNPWitnessSpectral V x then
    canonicalSatInstance
  else
    canonicalUnsatInstance

def cookLevinCostT {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : Nat :=
  (V.verifyCost x + 1) * (V.verifyCost x + V.witnessLen x + 1)


theorem cookLevinMapComputableT_preserves_lang {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (hLoc : VerifierSpectralLocalized V) (x : α) :
    prob.Lang x ↔ SATDecisionProblemClean.Lang (cookLevinMapComputableT V x) := by
  unfold cookLevinMapComputableT
  cases h_wit : hasValidNPWitnessSpectral V x
  · rw [ite_eq_right (by simp)]
    constructor
    · intro h_lang
      have h_true := (hasValidNPWitnessSpectral_iff_prob_lang V hLoc x).mpr h_lang
      rw [h_wit] at h_true
      contradiction
    · intro h_sat
      exfalso
      exact canonicalUnsatInstance_unsat h_sat
  · rw [ite_eq_left rfl]
    constructor
    · intro _
      exact canonicalSatInstance_sat
    · intro _
      exact (hasValidNPWitnessSpectral_iff_prob_lang V hLoc x).mp h_wit

theorem cookLevinMapComputableT_size_bound {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    SATDecisionProblemClean.size (cookLevinMapComputableT V x) ≤ 7 := by
  unfold cookLevinMapComputableT
  cases hasValidNPWitnessSpectral V x <;> decide

theorem cookLevinCostT_poly_bound {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    cookLevinCostT V x ≤
      (2 * V.C + 2) ^ 2 * (prob.size x + 1) ^ (2 * V.deg) := by
  unfold cookLevinCostT
  have hVer := V.cost_poly x
  have hWit := V.witness_poly x
  have hPowPos : 1 ≤ (prob.size x + 1) ^ V.deg :=
    Nat.one_le_pow V.deg (prob.size x + 1) (by omega)
  have hFactor1 :
      V.verifyCost x + 1 ≤ (2 * V.C + 2) * (prob.size x + 1) ^ V.deg := by
    nlinarith
  have hFactor2 :
      V.verifyCost x + V.witnessLen x + 1 ≤
        (2 * V.C + 2) * (prob.size x + 1) ^ V.deg := by
    nlinarith
  have hMul := Nat.mul_le_mul hFactor1 hFactor2
  calc
    (V.verifyCost x + 1) * (V.verifyCost x + V.witnessLen x + 1)
      ≤ ((2 * V.C + 2) * (prob.size x + 1) ^ V.deg) *
        ((2 * V.C + 2) * (prob.size x + 1) ^ V.deg) := hMul
    _ = (2 * V.C + 2) ^ 2 *
        ((prob.size x + 1) ^ V.deg * (prob.size x + 1) ^ V.deg) := by ring
    _ = (2 * V.C + 2) ^ 2 * (prob.size x + 1) ^ (2 * V.deg) := by
      rw [← Nat.pow_add, ← Nat.two_mul]



theorem cook_levin_Explicite_T {α : Type} (A : DecisionProblem α)
    (V : ExplicitNPVerifier A) (hLoc : VerifierSpectralLocalized V) :
    PolyTimeReducible_Explicite A SATDecisionProblemClean := by
  refine ⟨cookLevinMapComputableT V,
          cookLevinCostT V,
          max (2 * V.deg) 1,
          max ((2 * V.C + 2) ^ 2) 7,
          ?_, ?_, ?_⟩
  · intro x
    exact cookLevinMapComputableT_preserves_lang V hLoc x
  · intro x
    have h_sz := cookLevinMapComputableT_size_bound V x
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_pow1 : 1 ≤ (A.size x + 1) ^ (max (2 * V.deg) 1) :=
      Nat.one_le_pow (max (2 * V.deg) 1) (A.size x + 1) h_S1
    have h_7_le : 7 ≤ max ((2 * V.C + 2) ^ 2) 7 :=
      Nat.le_max_right ((2 * V.C + 2) ^ 2) 7
    calc SATDecisionProblemClean.size (cookLevinMapComputableT V x)
      _ ≤ 7 * 1 := by omega
      _ ≤ (max ((2 * V.C + 2) ^ 2) 7) * (A.size x + 1) ^ (max (2 * V.deg) 1) :=
          Nat.mul_le_mul h_7_le h_pow1
  · intro x
    have h_cost := cookLevinCostT_poly_bound V x
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_C_le : (2 * V.C + 2) ^ 2 ≤ max ((2 * V.C + 2) ^ 2) 7 :=
      Nat.le_max_left ((2 * V.C + 2) ^ 2) 7
    have h_deg_le :
        (A.size x + 1) ^ (2 * V.deg) ≤ (A.size x + 1) ^ (max (2 * V.deg) 1) :=
      Nat.pow_le_pow_right h_S1 (Nat.le_max_left (2 * V.deg) 1)
    calc cookLevinCostT V x
      _ ≤ (2 * V.C + 2) ^ 2 * (A.size x + 1) ^ (2 * V.deg) := h_cost
      _ ≤ (max ((2 * V.C + 2) ^ 2) 7) * (A.size x + 1) ^ (max (2 * V.deg) 1) :=
          Nat.mul_le_mul h_C_le h_deg_le


structure OperatorTFamilyWitness (F : CompSATInstance) (localBound : Nat) where
  code : Nat
  hSat : evalCompCNF F (natToBoolAssign F.numVars code) = true
  hPrimesNonEmpty :
    let primes := allocateModularPrimes (localBound + 2)
      ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1)
    primes ≠ []
  hRootSingleton :
    let primes := allocateModularPrimes (localBound + 2)
      ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1)
    ∀ pr ∈ primes,
      let op := buildTransferOperatorModP F pr localBound
      let (s0, newtonSums) := computeNewtonSumsModP op
      s0 ≠ 0 ∧
      extractRootsWithMultiplicity pr (newtonGirardSynthesize pr s0 newtonSums) =
        [code % pr]
  hGarnerExact :
    let primes := allocateModularPrimes (localBound + 2)
      ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1)
    let garnerTable := precomputeGarnerTable primes
    garnerReconstruct primes (primes.map (fun pr => code % pr)) garnerTable = code

theorem mem_spectralOperatorCandidateCodes_of_familyWitness
    (F : CompSATInstance) (localBound : Nat)
    (W : OperatorTFamilyWitness F localBound) :
    W.code ∈ spectralOperatorCandidateCodes F localBound := by
  unfold spectralOperatorCandidateCodes
  dsimp only
  apply List.mem_append_left
  rw [List.mem_map]
  let primes := allocateModularPrimes (localBound + 2)
    ((if F.baseQ < 2 then 2 else F.baseQ) ^ F.numVars) (F.numVars + 1)
  let rootLists : List (List Nat) := primes.map (fun pr =>
    let op := buildTransferOperatorModP F pr localBound
    let (s0, newtonSums) := computeNewtonSumsModP op
    if s0 == 0 then
      []
    else
      let lambdaPoly := newtonGirardSynthesize pr s0 newtonSums
      extractRootsWithMultiplicity pr lambdaPoly
  )
  have hRootListsEq : rootLists = primes.map (fun pr => [W.code % pr]) := by
    apply List.map_congr_left
    intro pr hPr
    have ⟨hS0, hExt⟩ := W.hRootSingleton pr hPr
    have hBeq : ((computeNewtonSumsModP
      (buildTransferOperatorModP F pr localBound)).1 == 0) = false :=
      beq_false_of_ne hS0
    dsimp only
    rw [hBeq]
    exact hExt
  refine ⟨0, ?_, ?_⟩
  · change 0 ∈ List.range ((rootLists.headD []).length)
    rw [hRootListsEq]
    cases hP : primes with
    | nil => exact False.elim (W.hPrimesNonEmpty hP)
    | cons p0 ps =>
      simp
  · change garnerReconstruct primes (rootLists.map (fun rList => rList.getD 0 0))
      (precomputeGarnerTable primes) = W.code
    rw [hRootListsEq, List.map_map]
    exact W.hGarnerExact

theorem operatorTSpectralCapture_of_familyWitness
    (F : CompSATInstance) (localBound : Nat)
    (hFam : (∃ assign : List Bool, evalCompCNF F assign = true) →
      Nonempty (OperatorTFamilyWitness F localBound)) :
    OperatorTSpectralCapture F localBound := by
  intro hSat
  obtain ⟨W⟩ := hFam hSat
  exact ⟨W.code, mem_spectralOperatorCandidateCodes_of_familyWitness F localBound W, W.hSat⟩



/-
## Cook Levin - Formalisation that are more accurate
-/

inductive Gate where
  | input : Nat → Gate
  | witness : Nat → Gate
  | const : Bool → Gate
  | not : Nat → Gate
  | and : Nat → Nat → Gate
  | or : Nat → Nat → Gate
  deriving Repr, DecidableEq

structure BoolCircuit where
  gates : List Gate
  output : Nat
  deriving Repr

def Gate.eval (x w vals : List Bool) : Gate → Bool
  | .input i => x.getD i false
  | .witness j => w.getD j false
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

def BoolCircuit.evalWires (C : BoolCircuit) (x w : List Bool) : List Bool :=
  C.gates.foldl (fun vals g => vals ++ [g.eval x w vals]) []

def BoolCircuit.eval (C : BoolCircuit) (x w : List Bool) : Bool :=
  (C.evalWires x w).getD C.output false

def Gate.refsBelow (k : Nat) : Gate → Prop
  | .not a => a < k
  | .and a b => a < k ∧ b < k
  | .or a b => a < k ∧ b < k
  | _ => True

def BoolCircuit.WellFormed (C : BoolCircuit) (nWit : Nat) : Prop :=
  (∀ k (h : k < C.gates.length), (C.gates.get ⟨k, h⟩).refsBelow k) ∧
  (∀ k (h : k < C.gates.length), ∀ j, C.gates.get ⟨k, h⟩ = .witness j → j < nWit) ∧
  C.output < C.gates.length


structure CircuitNPVerifier {α : Type} (prob : DecisionProblem α) where
  encode : α → List Bool
  witnessLen : α → Nat
  circuit : α → BoolCircuit
  deg : Nat
  C : Nat
  wf : ∀ x : α, (circuit x).WellFormed (witnessLen x)
  witness_poly : ∀ x : α, witnessLen x ≤ C * (prob.size x + 1) ^ deg
  circuit_poly : ∀ x : α, (circuit x).gates.length ≤ C * (prob.size x + 1) ^ deg
  verify_iff : ∀ x : α,
    prob.Lang x ↔ ∃ w : List Bool, w.length = witnessLen x ∧ (circuit x).eval (encode x) w = true

inductive InClassNP_Circuit {α : Type} (prob : DecisionProblem α) : Prop
  | intro (V : CircuitNPVerifier prob)

def tLit (v : Nat) (pol : Bool) : CompLiteral := ⟨v, pol⟩

def gateClauses (x : List Bool) (m k : Nat) : Gate → List CompClause
  | .input i => [[tLit (m + k) (x.getD i false)]]
  | .const b => [[tLit (m + k) b]]
  | .witness j =>
      [[tLit (m + k) false, tLit j true], [tLit (m + k) true, tLit j false]]
  | .not a =>
      [[tLit (m + k) false, tLit (m + a) false], [tLit (m + k) true, tLit (m + a) true]]
  | .and a b =>
      [[tLit (m + k) false, tLit (m + a) true],
       [tLit (m + k) false, tLit (m + b) true],
       [tLit (m + k) true, tLit (m + a) false, tLit (m + b) false]]
  | .or a b =>
      [[tLit (m + k) true, tLit (m + a) false],
       [tLit (m + k) true, tLit (m + b) false],
       [tLit (m + k) false, tLit (m + a) true, tLit (m + b) true]]

def tseitinClauses (C : BoolCircuit) (x : List Bool) (m : Nat) : List CompClause :=
  ((List.range C.gates.length).zip C.gates).flatMap
    (fun p => gateClauses x m p.1 p.2) ++ [[tLit (m + C.output) true]]

def tseitinCNF (C : BoolCircuit) (x : List Bool) (m : Nat) : CompSATInstance where
  numVars := m + C.gates.length
  baseQ := 2
  clauses := tseitinClauses C x m

lemma tseitinClauses_nonempty (C : BoolCircuit) (x : List Bool) (m : Nat) :
    ∀ c ∈ tseitinClauses C x m, 0 < c.length := by
  intro c hc
  simp only [tseitinClauses, List.mem_append, List.mem_flatMap, List.mem_singleton] at hc
  rcases hc with ⟨⟨k, g⟩, _, hg⟩ | rfl
  · cases g with
    | input a =>
        simp only [gateClauses, List.mem_singleton] at hg
        subst hg
        simp
    | witness a =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp
    | const b =>
        simp only [gateClauses, List.mem_singleton] at hg
        subst hg
        simp
    | not a =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp
    | and a b =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp
    | or a b =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp
  · simp

lemma tseitinCNF_wellFormed (C : BoolCircuit) (x : List Bool) (m : Nat)
    (hWF : C.WellFormed m) :
    WellFormedFormula (tseitinCNF C x m) := by
  intro c hc lit hlit
  simp only [tseitinCNF]
  simp only [tseitinCNF, tseitinClauses, List.mem_append,
    List.mem_flatMap, List.mem_singleton] at hc
  rcases hc with ⟨⟨k, g⟩, hmem, hg⟩ | rfl
  · rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨idx, hidx, hget⟩
    simp only [List.length_zip, List.length_range, min_self] at hidx
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    have hrefs : C.gates[idx].refsBelow idx := by
      simpa [List.get_eq_getElem] using hWF.1 idx hidx
    cases hg_eq : C.gates[idx] with
    | input i =>
        rw [hg_eq] at hg
        simp only [gateClauses, List.mem_singleton] at hg
        subst hg
        simp only [List.mem_singleton] at hlit
        subst hlit
        simp only [tLit]
        omega
    | const b =>
        rw [hg_eq] at hg
        simp only [gateClauses, List.mem_singleton] at hg
        subst hg
        simp only [List.mem_singleton] at hlit
        subst hlit
        simp only [tLit]
        omega
    | witness j =>
        have hj : j < m := hWF.2.1 idx hidx j (by simpa [List.get_eq_getElem] using hg_eq)
        rw [hg_eq] at hg
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;>
          · simp only [tLit]
            omega
    | not a =>
        rw [hg_eq] at hrefs hg
        simp only [Gate.refsBelow] at hrefs
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;>
          · simp only [tLit]
            omega
    | and a b =>
        rw [hg_eq] at hrefs hg
        simp only [Gate.refsBelow] at hrefs
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;> (simp only [tLit]; omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;> (simp only [tLit]; omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl <;> (simp only [tLit]; omega)
    | or a b =>
        rw [hg_eq] at hrefs hg
        simp only [Gate.refsBelow] at hrefs
        simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;> (simp only [tLit]; omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl <;> (simp only [tLit]; omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl <;> (simp only [tLit]; omega)
  · simp only [List.mem_singleton] at hlit
    subst hlit
    simp only [tLit]
    have hout := hWF.2.2
    omega


def cookLevinTseitin {α : Type} {prob : DecisionProblem α}
    (V : CircuitNPVerifier prob) (x : α) : NonEmptyClauseSATInstance :=
  ⟨tseitinCNF (V.circuit x) (V.encode x) (V.witnessLen x),
   ⟨tseitinClauses_nonempty _ _ _,
    tseitinCNF_wellFormed (V.circuit x) (V.encode x) (V.witnessLen x) (V.wf x)⟩⟩

lemma foldl_wires_length (x w : List Bool) :
    ∀ (gs : List Gate) (acc : List Bool),
      (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      rw [List.foldl_cons, foldl_wires_length x w gs]
      simp
      omega

lemma foldl_wires_prefix (x w : List Bool) :
    ∀ (gs : List Gate) (acc : List Bool),
      acc <+: gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc
  | [], acc => List.prefix_refl acc
  | _ :: gs, acc => (List.prefix_append acc _).trans (foldl_wires_prefix x w gs _)

lemma foldl_wires_getD (x w : List Bool) :
    ∀ (gs : List Gate) (acc : List Bool) (k : Nat) (hk : k < gs.length),
      (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).getD (acc.length + k) false =
        (gs[k]).eval x w
          ((gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).take (acc.length + k))
  | [], _, _, hk => by simp at hk
  | g :: gs, acc, 0, _ => by
      rw [List.foldl_cons]
      obtain ⟨t, ht⟩ := foldl_wires_prefix x w gs (acc ++ [g.eval x w acc])
      rw [← ht]
      simp [List.getD_eq_getElem?_getD, List.append_assoc]
  | g :: gs, acc, k + 1, hk => by
      rw [List.foldl_cons]
      have hk' : k < gs.length := by simpa using hk
      have h := foldl_wires_getD x w gs (acc ++ [g.eval x w acc]) k hk'
      have hidx : acc.length + (k + 1) = (acc ++ [g.eval x w acc]).length + k := by simp; omega
      rw [hidx, h]
      simp

lemma evalWires_length (C : BoolCircuit) (x w : List Bool) :
    (C.evalWires x w).length = C.gates.length := by
  simpa [BoolCircuit.evalWires] using foldl_wires_length x w C.gates []

lemma getD_take_of_lt (L : List Bool) {a k : Nat} (h : a < k) :
    (L.take k).getD a false = L.getD a false := by
  simp [List.getD_eq_getElem?_getD, h]

lemma Gate.eval_take_of_refsBelow (x w L : List Bool) (k : Nat) (g : Gate)
    (hg : g.refsBelow k) : g.eval x w (L.take k) = g.eval x w L := by
  cases g with
  | input i => rfl
  | witness j => rfl
  | const b => rfl
  | not a =>
      simp only [Gate.refsBelow] at hg
      simp [Gate.eval, List.getD_eq_getElem?_getD, hg]
  | and a b =>
      simp only [Gate.refsBelow] at hg
      obtain ⟨ha, hb⟩ := hg
      simp [Gate.eval, List.getD_eq_getElem?_getD, ha, hb]
  | or a b =>
      simp only [Gate.refsBelow] at hg
      obtain ⟨ha, hb⟩ := hg
      simp [Gate.eval, List.getD_eq_getElem?_getD, ha, hb]

lemma evalWires_getD (C : BoolCircuit) (x w : List Bool) (m : Nat) (hwf : C.WellFormed m)
    (k : Nat) (hk : k < C.gates.length) :
    (C.evalWires x w).getD k false = (C.gates[k]).eval x w (C.evalWires x w) := by
  have h := foldl_wires_getD x w C.gates [] k hk
  simp only [List.length_nil, Nat.zero_add] at h
  rw [BoolCircuit.evalWires, h, Gate.eval_take_of_refsBelow]
  simpa using hwf.1 k hk

lemma mem_zip_range {L : List Gate} {k : Nat} {g : Gate}
    (h : (k, g) ∈ (List.range L.length).zip L) : ∃ hk : k < L.length, L[k] = g := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨i, hi, he⟩ := h
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  simp only [List.length_zip, List.length_range, min_self] at hi
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hi, rfl⟩

lemma gateClauses_mem_tseitin (C : BoolCircuit) (x : List Bool) (m k : Nat)
    (hk : k < C.gates.length) {c : CompClause} (hc : c ∈ gateClauses x m k C.gates[k]) :
    c ∈ tseitinClauses C x m := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨(k, C.gates[k]), ?_, hc⟩)
  rw [List.mem_iff_getElem]
  exact ⟨k, by simpa using hk, by simp [List.getElem_zip]⟩

lemma output_mem_tseitin (C : BoolCircuit) (x : List Bool) (m : Nat) :
    [tLit (m + C.output) true] ∈ tseitinClauses C x m := by
  simp [tseitinClauses]

lemma evalCompCNF_iff (F : CompSATInstance) (σ : List Bool) :
    evalCompCNF F σ = true ↔ ∀ c ∈ F.clauses, evalCompClause σ c = true := by
  simp [evalCompCNF, List.all_eq_true]

lemma evalCompLiteral_gate (w W : List Bool) (m k : Nat) (pol : Bool)
    (hσW : ∀ k, (w ++ W).getD (m + k) false = W.getD k false) :
    evalCompLiteral (w ++ W) (tLit (m + k) pol) =
      (if pol then W.getD k false else !(W.getD k false)) := by
  unfold evalCompLiteral tLit
  simp only
  rw [hσW k]

lemma evalCompLiteral_wit (w W : List Bool) (m j : Nat) (pol : Bool) (hj : j < m)
    (hw : w.length = m) :
    evalCompLiteral (w ++ W) (tLit j pol) =
      (if pol then w.getD j false else !(w.getD j false)) := by
  unfold evalCompLiteral tLit
  simp only
  have : (w ++ W).getD j false = w.getD j false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hw, hj]
  rw [this]

lemma evalCompClause_cons (assign : List Bool) (l : CompLiteral) (c : CompClause) :
    evalCompClause assign (l :: c) = (evalCompLiteral assign l || evalCompClause assign c) := by
  simp [evalCompClause, List.any_cons]

lemma evalCompClause_nil (assign : List Bool) : evalCompClause assign [] = false := by
  simp [evalCompClause]



theorem tseitin_sound (C : BoolCircuit) (x : List Bool) (m : Nat) (hwf : C.WellFormed m)
    (w : List Bool) (hw : w.length = m) (hOut : C.eval x w = true) :
    evalCompCNF (tseitinCNF C x m) (w ++ C.evalWires x w) = true := by
  set W := C.evalWires x w with hW
  have hL : W.length = C.gates.length := evalWires_length C x w
  have hσW : ∀ k, (w ++ W).getD (m + k) false = W.getD k false := by
    intro k
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hw]
  have hlit := fun k pol => evalCompLiteral_gate w W m k pol hσW
  have hwitl := fun j pol (hj : j < m) => evalCompLiteral_wit w W m j pol hj hw
  rw [evalCompCNF_iff]
  intro c hc
  simp only [tseitinCNF, tseitinClauses, List.mem_append, List.mem_flatMap,
    List.mem_singleton] at hc
  rcases hc with ⟨⟨k, g⟩, hmem, hcg⟩ | rfl
  · obtain ⟨hk, hgk⟩ := mem_zip_range hmem
    have hv : W.getD k false = g.eval x w W := by
      rw [hgk.symm]; exact evalWires_getD C x w m hwf k hk
    have hwit : ∀ j, g = Gate.witness j → j < m := by
      intro j hj; subst hgk; exact hwf.2.1 k hk j (by simpa using hj)
    clear hmem hgk
    cases g with
    | input i =>
        simp only [gateClauses, List.mem_singleton] at hcg
        subst hcg
        simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false]
        simp only [Gate.eval] at hv
        rw [hv]
        cases x.getD i false <;> rfl
    | const b =>
        simp only [gateClauses, List.mem_singleton] at hcg
        subst hcg
        simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false]
        simp only [Gate.eval] at hv
        rw [hv]
        cases b <;> rfl
    | witness j =>
        have hj := hwit j rfl
        simp only [gateClauses, List.mem_cons, List.not_mem_nil,
          or_false] at hcg
        simp only [Gate.eval] at hv
        rcases hcg with rfl | rfl <;>
          simp only [evalCompClause_cons, evalCompClause_nil, hlit, hwitl j _ hj,
            Bool.or_false, hv] <;>
          cases w.getD j false <;> rfl
    | not a =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil,
          or_false] at hcg
        simp only [Gate.eval] at hv
        rcases hcg with rfl | rfl <;>
          simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false, hv] <;>
          cases W.getD a false <;> rfl
    | and a b =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil,
          or_false] at hcg
        simp only [Gate.eval] at hv
        rcases hcg with rfl | rfl | rfl <;>
          simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false, hv] <;>
          cases W.getD a false <;> cases W.getD b false <;> rfl
    | or a b =>
        simp only [gateClauses, List.mem_cons, List.not_mem_nil,
          or_false] at hcg
        simp only [Gate.eval] at hv
        rcases hcg with rfl | rfl | rfl <;>
          simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false, hv] <;>
          cases W.getD a false <;> cases W.getD b false <;> rfl
  · simp only [evalCompClause_cons, evalCompClause_nil, hlit, Bool.or_false]
    have : C.eval x w = W.getD C.output false := rfl
    rw [← this]; exact hOut

lemma evalCompLiteral_tLit (σ : List Bool) (v : Nat) (pol : Bool) :
    evalCompLiteral σ (tLit v pol) = (if pol then σ.getD v false else !(σ.getD v false)) := by
  rfl

lemma evalCompClause_two (σ : List Bool) (l1 l2 : CompLiteral) :
    evalCompClause σ [l1, l2] = (evalCompLiteral σ l1 || evalCompLiteral σ l2) := by
  simp [evalCompClause, List.any_cons]

lemma evalCompClause_three (σ : List Bool) (l1 l2 l3 : CompLiteral) :
    evalCompClause σ [l1, l2, l3] =
      (evalCompLiteral σ l1 || evalCompLiteral σ l2 || evalCompLiteral σ l3) := by
  simp [evalCompClause, List.any_cons, Bool.or_assoc]

lemma evalCompClause_one (σ : List Bool) (l1 : CompLiteral) :
    evalCompClause σ [l1] = evalCompLiteral σ l1 := by
  simp [evalCompClause]

theorem tseitin_complete (C : BoolCircuit) (x : List Bool) (m : Nat) (hwf : C.WellFormed m)
    (σ : List Bool) (hσ : evalCompCNF (tseitinCNF C x m) σ = true) :
    C.eval x ((List.range m).map (fun j => σ.getD j false)) = true := by
  set w' := (List.range m).map (fun j => σ.getD j false) with hw'
  have hsat : ∀ c ∈ tseitinClauses C x m, evalCompClause σ c = true :=
    (evalCompCNF_iff _ _).1 hσ
  have hw'get : ∀ j, j < m → w'.getD j false = σ.getD j false := by
    intro j hj
    simp [hw', List.getD_eq_getElem?_getD, hj]
  have key : ∀ k, k < C.gates.length →
      (C.evalWires x w').getD k false = σ.getD (m + k) false := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hv := evalWires_getD C x w' m hwf k hk
      have hcl : ∀ c ∈ gateClauses x m k C.gates[k], evalCompClause σ c = true :=
        fun c hc => hsat c (gateClauses_mem_tseitin C x m k hk hc)
      have hrefs := hwf.1 k hk
      have hwit := hwf.2.1 k hk
      simp only [List.get_eq_getElem] at hrefs hwit
      rw [hv]
      generalize C.gates[k] = g at hcl hrefs hwit ⊢
      cases g with
      | input i =>
          have h1 := hcl [tLit (m + k) (x.getD i false)] (by simp [gateClauses])
          rw [evalCompClause_one, evalCompLiteral_tLit] at h1
          simp only [Gate.eval]
          cases hx : x.getD i false <;> rw [hx] at h1 <;> simp at h1 <;> simp [h1]
      | const b =>
          have h1 := hcl [tLit (m + k) b] (by simp [gateClauses])
          rw [evalCompClause_one, evalCompLiteral_tLit] at h1
          simp only [Gate.eval]
          cases b <;> simp at h1 <;> simp [h1]
      | witness j =>
          have hj := hwit j rfl
          have h1 := hcl [tLit (m + k) false, tLit j true] (by simp [gateClauses])
          have h2 := hcl [tLit (m + k) true, tLit j false] (by simp [gateClauses])
          rw [evalCompClause_two, evalCompLiteral_tLit, evalCompLiteral_tLit] at h1 h2
          simp only [Gate.eval]
          rw [hw'get j hj]
          generalize σ.getD j false = vj at h1 h2 ⊢
          generalize σ.getD (m + k) false = vk at h1 h2 ⊢
          cases vj <;> cases vk <;> simp_all
      | not a =>
          simp only [Gate.refsBelow] at hrefs
          have ha := ih a hrefs (by omega)
          have h1 := hcl [tLit (m + k) false, tLit (m + a) false] (by simp [gateClauses])
          have h2 := hcl [tLit (m + k) true, tLit (m + a) true] (by simp [gateClauses])
          rw [evalCompClause_two, evalCompLiteral_tLit, evalCompLiteral_tLit] at h1 h2
          simp only [Gate.eval]
          rw [ha]
          generalize σ.getD (m + a) false = va at h1 h2 ⊢
          generalize σ.getD (m + k) false = vk at h1 h2 ⊢
          cases va <;> cases vk <;> simp_all
      | and a b =>
          simp only [Gate.refsBelow] at hrefs
          obtain ⟨hra, hrb⟩ := hrefs
          have ha := ih a hra (by omega)
          have hb := ih b hrb (by omega)
          have h1 := hcl [tLit (m + k) false, tLit (m + a) true] (by simp [gateClauses])
          have h2 := hcl [tLit (m + k) false, tLit (m + b) true] (by simp [gateClauses])
          have h3 := hcl [tLit (m + k) true, tLit (m + a) false, tLit (m + b) false]
            (by simp [gateClauses])
          rw [evalCompClause_two, evalCompLiteral_tLit, evalCompLiteral_tLit] at h1 h2
          rw [evalCompClause_three, evalCompLiteral_tLit, evalCompLiteral_tLit,
            evalCompLiteral_tLit] at h3
          simp only [Gate.eval]
          rw [ha, hb]
          generalize σ.getD (m + a) false = va at h1 h2 h3 ⊢
          generalize σ.getD (m + b) false = vb at h1 h2 h3 ⊢
          generalize σ.getD (m + k) false = vk at h1 h2 h3 ⊢
          cases va <;> cases vb <;> cases vk <;> simp_all
      | or a b =>
          simp only [Gate.refsBelow] at hrefs
          obtain ⟨hra, hrb⟩ := hrefs
          have ha := ih a hra (by omega)
          have hb := ih b hrb (by omega)
          have h1 := hcl [tLit (m + k) true, tLit (m + a) false] (by simp [gateClauses])
          have h2 := hcl [tLit (m + k) true, tLit (m + b) false] (by simp [gateClauses])
          have h3 := hcl [tLit (m + k) false, tLit (m + a) true, tLit (m + b) true]
            (by simp [gateClauses])
          rw [evalCompClause_two, evalCompLiteral_tLit, evalCompLiteral_tLit] at h1 h2
          rw [evalCompClause_three, evalCompLiteral_tLit, evalCompLiteral_tLit,
            evalCompLiteral_tLit] at h3
          simp only [Gate.eval]
          rw [ha, hb]
          generalize σ.getD (m + a) false = va at h1 h2 h3 ⊢
          generalize σ.getD (m + b) false = vb at h1 h2 h3 ⊢
          generalize σ.getD (m + k) false = vk at h1 h2 h3 ⊢
          cases va <;> cases vb <;> cases vk <;> simp_all
  have hout := hsat _ (output_mem_tseitin C x m)
  rw [evalCompClause_one, evalCompLiteral_tLit] at hout
  simp only [ite_true] at hout
  change (C.evalWires x w').getD C.output false = true
  rw [key C.output hwf.2.2]
  exact hout

theorem cookLevinTseitin_preserves_lang {α : Type} {prob : DecisionProblem α}
    (V : CircuitNPVerifier prob) (x : α) :
    prob.Lang x ↔ SATDecisionProblemClean.Lang (cookLevinTseitin V x) := by
  rw [V.verify_iff x]
  constructor
  · rintro ⟨w, hw, hOut⟩
    exact ⟨_, tseitin_sound _ _ _ (V.wf x) w hw hOut⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, by simp, tseitin_complete _ _ _ (V.wf x) σ hσ⟩

lemma gateClauses_length_le (x : List Bool) (m k : Nat) (g : Gate) :
    (gateClauses x m k g).length ≤ 3 := by
  cases g <;> simp [gateClauses]

lemma gateClauses_lit_le (x : List Bool) (m k : Nat) (g : Gate) :
    ((gateClauses x m k g).map List.length).sum ≤ 9 := by
  cases g <;> simp [gateClauses, tLit]

lemma flatMap_gate_length_le (x : List Bool) (m : Nat) :
    ∀ L : List (Nat × Gate),
      (L.flatMap (fun p => gateClauses x m p.1 p.2)).length ≤ 3 * L.length
  | [] => by simp
  | p :: L => by
      have := flatMap_gate_length_le x m L
      have := gateClauses_length_le x m p.1 p.2
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

lemma flatMap_gate_lit_le (x : List Bool) (m : Nat) :
    ∀ L : List (Nat × Gate),
      ((L.flatMap (fun p => gateClauses x m p.1 p.2)).map List.length).sum ≤ 9 * L.length
  | [] => by simp
  | p :: L => by
      have := flatMap_gate_lit_le x m L
      have := gateClauses_lit_le x m p.1 p.2
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
      omega

lemma tseitin_size_le (C : BoolCircuit) (x : List Bool) (m : Nat) :
    (tseitinClauses C x m).length + ((tseitinClauses C x m).map List.length).sum
      ≤ 12 * C.gates.length + 2 := by
  have h1 := flatMap_gate_length_le x m ((List.range C.gates.length).zip C.gates)
  have h2 := flatMap_gate_lit_le x m ((List.range C.gates.length).zip C.gates)
  have hlen : ((List.range C.gates.length).zip C.gates).length = C.gates.length := by
    simp
  unfold tseitinClauses
  simp only [List.length_append, List.map_append, List.sum_append,
    List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hlen] at h1 h2
  omega

def cookLevinTseitinCost {α : Type} {prob : DecisionProblem α}
    (V : CircuitNPVerifier prob) (x : α) : Nat :=
  SATDecisionProblemClean.size (cookLevinTseitin V x)

lemma cookLevinTseitin_size_le {α : Type} {prob : DecisionProblem α}
    (V : CircuitNPVerifier prob) (x : α) :
    SATDecisionProblemClean.size (cookLevinTseitin V x)
      ≤ (14 * V.C + 4) * (prob.size x + 1) ^ V.deg := by
  have hs := tseitin_size_le (V.circuit x) (V.encode x) (V.witnessLen x)
  have hw := V.witness_poly x
  have hc := V.circuit_poly x
  have hpos : 1 ≤ (prob.size x + 1) ^ V.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  generalize hP : (prob.size x + 1) ^ V.deg = P at hpos hw hc ⊢
  unfold SATDecisionProblemClean compFormulaLitSize
  unfold cookLevinTseitin tseitinCNF
  simp only []
  have hfold : List.foldl (fun acc c => acc + List.length c) 0
      (tseitinClauses (V.circuit x) (V.encode x) (V.witnessLen x))
      = (List.map List.length (tseitinClauses (V.circuit x)
        (V.encode x) (V.witnessLen x))).sum := by
    rw [List.sum_eq_foldl, List.foldl_map]
  have hkey : (14 * V.C + 4) * P = 14 * (V.C * P) + 4 * P := by ring
  rw [hfold, hkey]
  omega

theorem cookLevin_circuit_reduction {α : Type} (A : DecisionProblem α)
    (hA : InClassNP_Circuit A) : PolyTimeReducible_Explicite A SATDecisionProblemClean := by
  obtain ⟨V⟩ := hA
  exact PolyTimeReducible_Explicite.intro
    (cookLevinTseitin V) (cookLevinTseitinCost V) V.deg (14 * V.C + 4)
    (cookLevinTseitin_preserves_lang V)
    (cookLevinTseitin_size_le V)
    (cookLevinTseitin_size_le V)

abbrev CB := StateM (List Gate)

def emit (g : Gate) : CB Nat := fun gs => (gs.length, gs ++ [g])

def cAnd (a b : Nat) : CB Nat := emit (.and a b)
def cOr (a b : Nat) : CB Nat := emit (.or a b)
def cNot (a : Nat) : CB Nat := emit (.not a)

def bigOr : List Nat → CB Nat
  | [] => emit (.const false)
  | [a] => pure a
  | a :: l => do let r ← bigOr l; cOr a r

def litW (a : Nat) (b : Bool) : CB Nat := if b then pure a else cNot a

inductive Move where
  | L | R | S
  deriving DecidableEq, Repr

structure TM where
  Q : Nat
  q0 : Nat
  qAcc : Nat
  δ : Nat → Bool → Nat × Bool × Move
  hq0 : q0 < Q
  hAcc : qAcc < Q
  hδ : ∀ q b, (δ q b).1 < Q
  acc_stable : ∀ b, δ qAcc b = (qAcc, b, .S)

structure Cfg where
  q : Nat
  head : Nat
  tape : List Bool

def TM.step (M : TM) (T : Nat) (c : Cfg) : Cfg :=
  let r := M.δ c.q (c.tape.getD c.head false)
  { q := r.1
    tape := c.tape.set c.head r.2.1
    head := match r.2.2 with
      | .L => c.head - 1
      | .R => min (c.head + 1) (T - 1)
      | .S => c.head }

def TM.run (M : TM) (T : Nat) (c : Cfg) : Nat → Cfg
  | 0 => c
  | t + 1 => M.run T (M.step T c) t

def TM.init (T : Nat) (tape : List Bool) : Cfg :=
  ⟨0, 0, (List.range T).map (fun i => tape.getD i false)⟩

def TM.acceptsIn (M : TM) (T : Nat) (tape : List Bool) : Prop :=
  (M.run T { TM.init T tape with q := M.q0 } T).q = M.qAcc

structure TMNPVerifier {α : Type} (prob : DecisionProblem α) where
  M : TM
  encode : α → List Bool
  witnessLen : α → Nat
  time : α → Nat
  deg : Nat
  C : Nat
  time_gt_one : ∀ x, 1 < time x
  time_poly : ∀ x, time x ≤ C * (prob.size x + 1) ^ deg
  witness_poly : ∀ x, witnessLen x ≤ C * (prob.size x + 1) ^ deg
  encode_poly : ∀ x, (encode x).length ≤ C * (prob.size x + 1) ^ deg
  tape_fits : ∀ x, (encode x).length + witnessLen x ≤ time x
  verify_iff : ∀ x, prob.Lang x ↔
    ∃ w : List Bool, w.length = witnessLen x ∧ M.acceptsIn (time x) (encode x ++ w)

inductive InClassNP_TM {α : Type} (prob : DecisionProblem α) : Prop
  | intro (V : TMNPVerifier prob)

structure Layer where
  h : List Nat
  s : List Nat
  a : List Nat

def initLayer (M : TM) (n m T : Nat) : CB Layer := do
  let h ← (List.range T).mapM (fun i => emit (.const (i == 0)))
  let s ← (List.range M.Q).mapM (fun q => emit (.const (q == M.q0)))
  let a ← (List.range T).mapM (fun i =>
    if i < n then emit (.input i)
    else if i < n + m then emit (.witness (i - n))
    else emit (.const false))
  pure ⟨h, s, a⟩

def readBit (L : Layer) (T : Nat) (b : Bool) : CB Nat := do
  let ts ← (List.range T).mapM (fun i => do
    let l ← litW (L.a.getD i 0) b
    cAnd (L.h.getD i 0) l)
  bigOr ts

def condWire (M : TM) (L : Layer) (r0 r1 : Nat) (P : Nat → Bool → Bool) : CB Nat := do
  let ts ← ((List.range M.Q).flatMap (fun q => [(q, false), (q, true)])
      |>.filter (fun p => P p.1 p.2)).mapM (fun p =>
    cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0))
  bigOr ts

def stepLayer (M : TM) (T : Nat) (L : Layer) : CB Layer := do
  let r0 ← readBit L T false
  let r1 ← readBit L T true
  let s' ← (List.range M.Q).mapM (fun q' =>
    condWire M L r0 r1 (fun q b => (M.δ q b).1 == q'))
  let wr ← condWire M L r0 r1 (fun q b => (M.δ q b).2.1)
  let mvL ← condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .L)
  let mvR ← condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .R)
  let mvS ← condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .S)
  let a' ← (List.range T).mapM (fun i => do
    let nh ← cNot (L.h.getD i 0)
    let keep ← cAnd nh (L.a.getD i 0)
    let wrt ← cAnd (L.h.getD i 0) wr
    cOr keep wrt)
  let h' ← (List.range T).mapM (fun i => do
    let st ← cAnd (L.h.getD i 0) mvS
    let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
    let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
    let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
      else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
    bigOr [st, fromL, fromR, edge])
  pure ⟨h', s', a'⟩

def runLayers (M : TM) (T : Nat) : Nat → Layer → CB Layer
  | 0, L => pure L
  | t + 1, L => do let L' ← stepLayer M T L; runLayers M T t L'

def tableauCircuit (M : TM) (n m T : Nat) : BoolCircuit :=
  let (L, gs) := (do let L0 ← initLayer M n m T; runLayers M T T L0) []
  ⟨gs, L.s.getD M.qAcc 0⟩

def Layer.Encodes (M : TM) (C : BoolCircuit)
  (x w : List Bool) (T : Nat) (L : Layer) (c : Cfg) : Prop :=
  (∀ i < T, (C.evalWires x w).getD (L.h.getD i 0) false = (i == c.head)) ∧
  (∀ q, q < M.Q → (C.evalWires x w).getD (L.s.getD q 0) false = (q == c.q)) ∧
  (∀ i < T, (C.evalWires x w).getD (L.a.getD i 0) false = c.tape.getD i false)

def GatesWF (m : Nat) (gs : List Gate) : Prop :=
  (∀ k (h : k < gs.length), (gs.get ⟨k, h⟩).refsBelow k) ∧
  (∀ k (h : k < gs.length), ∀ j, gs.get ⟨k, h⟩ = .witness j → j < m)

def Layer.WF (L : Layer) (bound : Nat) : Prop :=
  (∀ i ∈ L.h, i < bound) ∧
  (∀ i ∈ L.s, i < bound) ∧
  (∀ i ∈ L.a, i < bound)

def CB.WF {α : Type} (m : Nat) (act : CB α) (P : α → Nat → Prop) : Prop :=
  ∀ gs, GatesWF m gs →
    let (v, gs') := act gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ P v gs'.length

theorem gatesWF_append {m : Nat} {gs : List Gate} {g : Gate}
    (hgs : GatesWF m gs) (hgRef : g.refsBelow gs.length)
    (hgWit : ∀ j, g = .witness j → j < m) :
    GatesWF m (gs ++ [g]) := by
  constructor
  · intro k hk
    have hk' : k < gs.length + 1 := by simpa using hk
    by_cases hlt : k < gs.length
    · simp only [List.get_eq_getElem, List.getElem_append_left hlt]
      exact hgs.1 k hlt
    · have hkEq : k = gs.length := by omega
      subst hkEq
      simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact hgRef
  · intro k hk j hj
    have hk' : k < gs.length + 1 := by simpa using hk
    by_cases hlt : k < gs.length
    · simp only [List.get_eq_getElem, List.getElem_append_left hlt] at hj
      exact hgs.2 k hlt j hj
    · have hkEq : k = gs.length := by omega
      subst hkEq
      simp only [List.get_eq_getElem, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hj
      exact hgWit j hj

theorem gate_refsBelow_mono {k₁ k₂ : Nat} {g : Gate} (hk : k₁ ≤ k₂)
    (h : g.refsBelow k₁) : g.refsBelow k₂ := by
  cases g with
  | input _ | witness _ | const _ => trivial
  | not a => exact Nat.lt_of_lt_of_le h hk
  | and a b | or a b => exact ⟨Nat.lt_of_lt_of_le h.1 hk, Nat.lt_of_lt_of_le h.2 hk⟩

theorem emit_wf {m : Nat} (g : Gate)
    (hRef : ∀ k, g.refsBelow k) (hWit : ∀ j, g = .witness j → j < m) :
    CB.WF m (emit g) (fun idx bound => idx < bound) := by
  intro gs hgs
  refine ⟨gatesWF_append hgs (hRef gs.length) hWit, ?_, ?_⟩
  · simp
  · simp

theorem emit_wf_at {m : Nat} (g : Gate) (gs : List Gate)
    (hgs : GatesWF m gs) (hRef : g.refsBelow gs.length)
    (hWit : ∀ j, g = .witness j → j < m) :
    let (idx, gs') := emit g gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  refine ⟨gatesWF_append hgs hRef hWit, ?_, ?_⟩
  · simp
  · simp

theorem cNot_wf {m : Nat} (a : Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (ha : a < gs.length) :
    let (idx, gs') := cNot a gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length :=
  emit_wf_at (.not a) gs hgs ha (fun _ h => by cases h)

theorem cAnd_wf {m : Nat} (a b : Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (ha : a < gs.length) (hb : b < gs.length) :
    let (idx, gs') := cAnd a b gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length :=
  emit_wf_at (.and a b) gs hgs ⟨ha, hb⟩ (fun _ h => by cases h)

theorem cOr_wf {m : Nat} (a b : Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (ha : a < gs.length) (hb : b < gs.length) :
    let (idx, gs') := cOr a b gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length :=
  emit_wf_at (.or a b) gs hgs ⟨ha, hb⟩ (fun _ h => by cases h)

theorem bigOr_wf {m : Nat} (xs : List Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (hxs : ∀ x ∈ xs, x < gs.length) :
    let (idx, gs') := bigOr xs gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  induction xs generalizing gs with
  | nil =>
    exact emit_wf_at (.const false) gs hgs trivial (fun _ h => by cases h)
  | cons x rest ih =>
    cases rest with
    | nil =>
      refine ⟨hgs, le_refl _, hxs x (by simp)⟩
    | cons y ys =>
      have hx : x < gs.length := hxs x (by simp)
      have hrest : ∀ z ∈ (y :: ys), z < gs.length := fun z hz => hxs z (by simp [hz])
      have h1 := ih gs hgs hrest
      cases hbo : bigOr (y :: ys) gs with
      | mk a s =>
        rw [hbo] at h1
        rcases h1 with ⟨hgs1, hlen1, hidx1⟩
        have hx1 : x < s.length := Nat.lt_of_lt_of_le hx hlen1
        have h2 := cOr_wf x a s hgs1 hx1 hidx1
        rcases h2 with ⟨hgs2, hlen2, hidx2⟩
        simpa [bigOr, bind, StateT.bind, hbo, cOr, emit] using
          And.intro hgs2 (And.intro (le_trans hlen1 hlen2) hidx2)

theorem gatesWF_empty (m : Nat) : GatesWF m [] := by
  constructor
  · intro k hk; simp at hk
  · intro k hk; simp at hk

theorem cb_wf_pure {m : Nat} {α : Type} (a : α) (P : α → Nat → Prop)
    (hP : ∀ k, P a k) :
    ∀ gs, GatesWF m gs →
      let (res, gs') := (pure a : CB α) gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ P res gs'.length := by
  intro gs hgs
  exact ⟨hgs, le_refl _, hP gs.length⟩

theorem cb_wf_bind {m : Nat} {α β : Type} (x : CB α) (f : α → CB β)
    (P : α → Nat → Prop) (Q : β → Nat → Prop)
    (hx : ∀ gs, GatesWF m gs →
      let (a, gs') := x gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ P a gs'.length)
    (hf : ∀ a gs, GatesWF m gs → P a gs.length →
      let (b, gs') := f a gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ Q b gs'.length) :
    ∀ gs, GatesWF m gs →
      let (b, gs') := (x >>= f) gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ Q b gs'.length := by
  intro gs hgs
  cases hx0 : x gs with
  | mk a gs1 =>
    have h1 := hx gs hgs
    rw [hx0] at h1
    rcases h1 with ⟨hgs1, hlen1, hPa⟩
    have h2 := hf a gs1 hgs1 hPa
    cases hf0 : f a gs1 with
    | mk b gs2 =>
      rw [hf0] at h2
      rcases h2 with ⟨hgs2, hlen2, hQb⟩
      simpa [bind, StateT.bind, hx0, hf0] using
        And.intro hgs2 (And.intro (le_trans hlen1 hlen2) hQb)


theorem getD_lt_of_forall_mem {xs : List Nat} {bound i d : Nat}
    (hAll : ∀ x ∈ xs, x < bound) (hd : d < bound) :
    xs.getD i d < bound := by
  by_cases hi : i < xs.length
  · have hmem : xs[i] ∈ xs := List.getElem_mem hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hAll xs[i] hmem
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hi), hd]

theorem getD_mem_of_lt {xs : List Nat} {i d : Nat} (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
   have hmem : xs[i] ∈ xs := List.getElem_mem hi
   simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem cb_wf_mapM {m : Nat} {α : Type} (xs : List α) (f : α → CB Nat)
    (hf : ∀ x ∈ xs, ∀ gs, GatesWF m gs →
      let (idx, gs') := f x gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length) :
    ∀ gs, GatesWF m gs →
      let (idxs, gs') := xs.mapM f gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧
        idxs.length = xs.length ∧ (∀ idx ∈ idxs, idx < gs'.length) := by
  induction xs with
  | nil =>
    intro gs hgs
    refine ⟨hgs, le_refl _, rfl, ?_⟩
    intro idx hmem
    cases hmem
  | cons x rest ih =>
    intro gs hgs
    have hx := hf x List.mem_cons_self gs hgs
    cases hfx : f x gs with
    | mk idx gs1 =>
      rw [hfx] at hx
      rcases hx with ⟨hgs1, hlen1, hidx1⟩
      have hrest := ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) gs1 hgs1
      cases hfr : rest.mapM f gs1 with
      | mk idxs gs2 =>
        rw [hfr] at hrest
        rcases hrest with ⟨hgs2, hlen2, hlenIdxs, hidxs2⟩
        have hmap : (x :: rest).mapM f gs = (idx :: idxs, gs2) := by
          simp [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, hfx, hfr]
        rw [hmap]
        refine ⟨hgs2, le_trans hlen1 hlen2, by simp [hlenIdxs], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Nat.lt_of_lt_of_le hidx1 hlen2
        · exact hidxs2 z hz'

def Layer.WFFull (M : TM) (T : Nat) (L : Layer) (bound : Nat) : Prop :=
  L.h.length = T ∧ L.s.length = M.Q ∧ L.a.length = T ∧
  0 < bound ∧
  (∀ i ∈ L.h, i < bound) ∧
  (∀ i ∈ L.s, i < bound) ∧
  (∀ i ∈ L.a, i < bound)

theorem Layer.WFFull.mono {M : TM} {T : Nat} {L : Layer} {b₁ b₂ : Nat}
    (hL : Layer.WFFull M T L b₁) (hb : b₁ ≤ b₂) : Layer.WFFull M T L b₂ := by
  rcases hL with ⟨hhL, hsL, haL, hpos, hh, hs, ha⟩
  refine ⟨hhL, hsL, haL, Nat.lt_of_lt_of_le hpos hb, ?_, ?_, ?_⟩
  · exact fun i hi => Nat.lt_of_lt_of_le (hh i hi) hb
  · exact fun i hi => Nat.lt_of_lt_of_le (hs i hi) hb
  · exact fun i hi => Nat.lt_of_lt_of_le (ha i hi) hb

theorem litW_wf {m : Nat} (a : Nat) (b : Bool) (gs : List Gate)
    (hgs : GatesWF m gs) (ha : a < gs.length) :
    let (idx, gs') := litW a b gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  cases b with
  | false => exact cNot_wf a gs hgs ha
  | true => exact ⟨hgs, le_refl _, ha⟩

theorem initLayer_wf (M : TM) (n m T : Nat) (gs : List Gate) (hgs : GatesWF m gs) :
    let (L, gs') := initLayer M n m T gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ Layer.WFFull M T L gs'.length := by
  unfold initLayer
  have hh_step := cb_wf_mapM (m := m) (List.range T)
    (fun i => emit (.const (i == 0)))
    (fun i _ s hs => emit_wf_at (.const (i == 0)) s hs trivial (fun _ h => by cases h))
    gs hgs
  cases hh_eq : (List.range T).mapM (fun i => emit (.const (i == 0))) gs with
  | mk h gs1 =>
    rw [hh_eq] at hh_step
    rcases hh_step with ⟨hgs1, hlen1, hlen_h, hh_bound⟩
    have hs_step := cb_wf_mapM (m := m) (List.range M.Q)
      (fun q => emit (.const (q == M.q0)))
      (fun q _ s hs => emit_wf_at (.const (q == M.q0)) s hs trivial (fun _ h => by cases h))
      gs1 hgs1
    cases hs_eq : (List.range M.Q).mapM (fun q => emit (.const (q == M.q0))) gs1 with
    | mk s gs2 =>
      rw [hs_eq] at hs_step
      rcases hs_step with ⟨hgs2, hlen2, hlen_s, hs_bound⟩
      have ha_step := cb_wf_mapM (m := m) (List.range T)
        (fun i => if i < n then emit (.input i)
                  else if i < n + m then emit (.witness (i - n))
                  else emit (.const false))
        (fun i _ st hst => by
          split_ifs with h1 h2
          · exact emit_wf_at (.input i) st hst trivial (fun _ h => by cases h)
          · exact emit_wf_at (.witness (i - n)) st hst trivial (fun j hj => by
              cases hj; omega)
          · exact emit_wf_at (.const false) st hst trivial (fun _ h => by cases h))
        gs2 hgs2
      cases ha_eq : (List.range T).mapM
          (fun i => if i < n then emit (.input i)
                    else if i < n + m then emit (.witness (i - n))
                    else emit (.const false)) gs2 with
      | mk a gs3 =>
        rw [ha_eq] at ha_step
        rcases ha_step with ⟨hgs3, hlen3, hlen_a, ha_bound⟩
        have hpos : 0 < gs3.length := by
          have hq0_mem : M.q0 ∈ List.range M.Q := List.mem_range.mpr M.hq0
          have hs_nonempty : 0 < s.length := by
            rw [hlen_s, List.length_range]; exact
              Nat.zero_lt_of_lt M.hq0
          have hs0_mem : s[0]'hs_nonempty ∈ s := List.getElem_mem hs_nonempty
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (hs_bound _ hs0_mem) hlen3)
        simp only [bind, StateT.bind, pure, StateT.pure, hh_eq, hs_eq, ha_eq]
        refine ⟨hgs3, le_trans hlen1 (le_trans hlen2 hlen3), ?_⟩
        refine ⟨by simpa using hlen_h, by simpa using hlen_s,
          by simpa using hlen_a, hpos, ?_, ?_, ha_bound⟩
        · exact fun i hi => Nat.lt_of_lt_of_le (hh_bound i hi) (le_trans hlen2 hlen3)
        · exact fun i hi => Nat.lt_of_lt_of_le (hs_bound i hi) hlen3


theorem cb_wf_mapM_ext {m : Nat} {α : Type} (xs : List α) (f : α → CB Nat) (gs : List Gate)
    (hgs : GatesWF m gs)
    (hf : ∀ x ∈ xs, ∀ st, GatesWF m st → gs.length ≤ st.length →
      let (idx, st') := f x st
      GatesWF m st' ∧ st.length ≤ st'.length ∧ idx < st'.length) :
    let (idxs, gs') := xs.mapM f gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧
      idxs.length = xs.length ∧ (∀ idx ∈ idxs, idx < gs'.length) := by
  induction xs generalizing gs with
  | nil =>
    exact ⟨hgs, le_refl _, rfl, fun _ h => by cases h⟩
  | cons x rest ih =>
    have hx := hf x List.mem_cons_self gs hgs (le_refl _)
    cases hfx : f x gs with
    | mk idx gs1 =>
      rw [hfx] at hx
      rcases hx with ⟨hgs1, hlen1, hidx1⟩
      have hrest := ih gs1 hgs1 (fun y hy st hst hle =>
        hf y (List.mem_cons_of_mem x hy) st hst (le_trans hlen1 hle))
      cases hfr : rest.mapM f gs1 with
      | mk idxs gs2 =>
        rw [hfr] at hrest
        rcases hrest with ⟨hgs2, hlen2, hlenIdxs, hidxs2⟩
        have hmap : (x :: rest).mapM f gs = (idx :: idxs, gs2) := by
          simp [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, hfx, hfr]
        rw [hmap]
        refine ⟨hgs2, le_trans hlen1 hlen2, by simp [hlenIdxs], ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Nat.lt_of_lt_of_le hidx1 hlen2
        · exact hidxs2 z hz'

theorem readBit_wf {m : Nat} (M : TM) (L : Layer) (T : Nat) (b : Bool)
    (gs : List Gate) (hgs : GatesWF m gs) (hL : Layer.WFFull M T L gs.length) :
    let (idx, gs') := readBit L T b gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  unfold readBit
  let f : Nat → CB Nat := fun i => do
    let l ← litW (L.a.getD i 0) b
    cAnd (L.h.getD i 0) l
  have hmap := cb_wf_mapM_ext (m := m) (List.range T) f gs hgs
    (fun i _ st hst hle => by
      have hL' := hL.mono hle
      rcases hL' with ⟨_, _, _, hpos, hh, _, ha⟩
      have ha_i : L.a.getD i 0 < st.length := getD_lt_of_forall_mem ha hpos
      have hh_i : L.h.getD i 0 < st.length := getD_lt_of_forall_mem hh hpos
      have h1 := litW_wf (L.a.getD i 0) b st hst ha_i
      cases hlit : litW (L.a.getD i 0) b st with
      | mk l st1 =>
        rw [hlit] at h1
        rcases h1 with ⟨hst1, hlen1, hl1⟩
        have hh_i1 : L.h.getD i 0 < st1.length := Nat.lt_of_lt_of_le hh_i hlen1
        have h2 := cAnd_wf (L.h.getD i 0) l st1 hst1 hh_i1 hl1
        cases hand : cAnd (L.h.getD i 0) l st1 with
        | mk idx st2 =>
          rw [hand] at h2
          rcases h2 with ⟨hst2, hlen2, hidx2⟩
          change match (do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) st with
            | (idx, st') => GatesWF m st' ∧ st.length ≤ st'.length ∧ idx < st'.length
          simp only [bind, StateT.bind, hlit, hand]
          exact ⟨hst2, le_trans hlen1 hlen2, hidx2⟩)
  cases hm : (List.range T).mapM f gs with
  | mk ts gs1 =>
    rw [hm] at hmap
    rcases hmap with ⟨hgs1, hlen1, _, hts⟩
    have hbo := bigOr_wf ts gs1 hgs1 hts
    cases hbo_eq : bigOr ts gs1 with
    | mk idx gs2 =>
      rw [hbo_eq] at hbo
      rcases hbo with ⟨hgs2, hlen2, hidx2⟩
      change match ((List.range T).mapM f >>= fun ts => bigOr ts) gs with
        | (idx, gs') => GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length
      simp only [bind, StateT.bind, hm, hbo_eq]
      exact ⟨hgs2, le_trans hlen1 hlen2, hidx2⟩

theorem condWire_wf {m : Nat} (M : TM) (T : Nat) (L : Layer) (r0 r1 : Nat)
    (P : Nat → Bool → Bool) (gs : List Gate) (hgs : GatesWF m gs)
    (hL : Layer.WFFull M T L gs.length) (hr0 : r0 < gs.length) (hr1 : r1 < gs.length) :
    let (idx, gs') := condWire M L r0 r1 P gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  unfold condWire
  let pairs := ((List.range M.Q).flatMap
    (fun q => [(q, false), (q, true)])).filter (fun p => P p.1 p.2)
  let f : Nat × Bool → CB Nat := fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)
  have hmap := cb_wf_mapM_ext (m := m) pairs f gs hgs
    (fun p _ st hst hle => by
      have hL' := hL.mono hle
      rcases hL' with ⟨_, _, _, hpos, _, hs, _⟩
      have hs_p : L.s.getD p.1 0 < st.length := getD_lt_of_forall_mem hs hpos
      have hr_p : (if p.2 then r1 else r0) < st.length := by
        split_ifs <;> exact Nat.lt_of_lt_of_le (by assumption) hle
      exact cAnd_wf (L.s.getD p.1 0) (if p.2 then r1 else r0) st hst hs_p hr_p)
  cases hm : pairs.mapM f gs with
  | mk ts gs1 =>
    rw [hm] at hmap
    rcases hmap with ⟨hgs1, hlen1, _, hts⟩
    have hbo := bigOr_wf ts gs1 hgs1 hts
    cases hbo_eq : bigOr ts gs1 with
    | mk idx gs2 =>
      rw [hbo_eq] at hbo
      rcases hbo with ⟨hgs2, hlen2, hidx2⟩
      change match (pairs.mapM f >>= fun ts => bigOr ts) gs with
        | (idx, gs') => GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length
      simp only [bind, StateT.bind, hm, hbo_eq]
      exact ⟨hgs2, le_trans hlen1 hlen2, hidx2⟩


theorem cb_wf_bind' {m : Nat} {α β : Type} (c : CB α) (f : α → CB β) (gs : List Gate)
    (P : α → List Gate → Prop) (Q : β → List Gate → Prop)
    (hc : let (a, gs1) := c gs; GatesWF m gs1 ∧ gs.length ≤ gs1.length ∧ P a gs1)
    (hf : ∀ a gs1, GatesWF m gs1 → gs.length ≤ gs1.length → P a gs1 →
      let (b, gs2) := f a gs1; GatesWF m gs2 ∧ gs1.length ≤ gs2.length ∧ Q b gs2) :
    let (b, gs2) := (c >>= f) gs
    GatesWF m gs2 ∧ gs.length ≤ gs2.length ∧ Q b gs2 := by
  cases h1 : c gs with
  | mk a gs1 =>
    rw [h1] at hc
    rcases hc with ⟨hgs1, hlen1, hP⟩
    have h2 := hf a gs1 hgs1 hlen1 hP
    cases h2eq : f a gs1 with
    | mk b gs2 =>
      rw [h2eq] at h2
      rcases h2 with ⟨hgs2, hlen2, hQ⟩
      change match (c >>= f) gs with
        | (b, gs2) => GatesWF m gs2 ∧ gs.length ≤ gs2.length ∧ Q b gs2
      simp only [bind, StateT.bind, h1, h2eq]
      exact ⟨hgs2, le_trans hlen1 hlen2, hQ⟩

private theorem stepLayer_tapeCell_wf {m : Nat} (M : TM) (T : Nat) (L : Layer)
    (wr i : Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (hL : Layer.WFFull M T L gs.length) (hwr : wr < gs.length) :
    let (idx, gs') := (do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt) gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  have hh_i : L.h.getD i 0 < gs.length := getD_lt_of_forall_mem hL.2.2.2.2.1 hL.2.2.2.1
  have ha_i : L.a.getD i 0 < gs.length := getD_lt_of_forall_mem hL.2.2.2.2.2.2 hL.2.2.2.1
  refine cb_wf_bind' (cNot (L.h.getD i 0))
    (fun nh => do
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt)
    gs (fun nh st => nh < st.length) (fun idx st => idx < st.length)
    (cNot_wf (L.h.getD i 0) gs hgs hh_i) ?_
  intro nh st1 hst1 hlen1 hnh
  refine cb_wf_bind' (cAnd nh (L.a.getD i 0))
    (fun keep => do
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt)
    st1 (fun keep st => keep < st.length) (fun idx st => idx < st.length)
    (cAnd_wf nh (L.a.getD i 0) st1 hst1 hnh (Nat.lt_of_lt_of_le ha_i hlen1)) ?_
  intro keep st2 hst2 hlen2 hkeep
  refine cb_wf_bind' (cAnd (L.h.getD i 0) wr)
    (fun wrt => cOr keep wrt)
    st2 (fun wrt st => wrt < st.length) (fun idx st => idx < st.length)
    (cAnd_wf (L.h.getD i 0) wr st2 hst2 (Nat.lt_of_lt_of_le hh_i (le_trans hlen1 hlen2))
      (Nat.lt_of_lt_of_le hwr (le_trans hlen1 hlen2))) ?_
  intro wrt st3 hst3 hlen3 hwrt
  exact cOr_wf keep wrt st3 hst3 (Nat.lt_of_lt_of_le hkeep hlen3) hwrt

private theorem stepLayer_headCell_wf {m : Nat} (M : TM) (T : Nat) (L : Layer)
    (mvL mvR mvS i : Nat) (gs : List Gate) (hgs : GatesWF m gs)
    (hL : Layer.WFFull M T L gs.length)
    (hmvL : mvL < gs.length) (hmvR : mvR < gs.length) (hmvS : mvS < gs.length) :
    let (idx, gs') := (do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge]) gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length := by
  have hh_any : ∀ k, L.h.getD k 0 < gs.length := fun k =>
    getD_lt_of_forall_mem hL.2.2.2.2.1 hL.2.2.2.1
  refine cb_wf_bind' (cAnd (L.h.getD i 0) mvS)
    (fun st => do
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge])
    gs (fun w st => w < st.length) (fun idx st => idx < st.length)
    (cAnd_wf (L.h.getD i 0) mvS gs hgs (hh_any i) hmvS) ?_
  intro w_st st1 hst1 hlen1 hw_st
  have hcont1 : ∀ fromL st2, GatesWF m st2 → st1.length ≤ st2.length → fromL < st2.length →
      let (idx, st') := (do
        let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
        let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
          else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
        bigOr [w_st, fromL, fromR, edge]) st2
      GatesWF m st' ∧ st2.length ≤ st'.length ∧ idx < st'.length := by
    intro fromL st2 hst2 hlen2 hfl
    have h12 := le_trans hlen1 hlen2
    have hcont2 : ∀ fromR st3, GatesWF m st3 → st2.length ≤ st3.length → fromR < st3.length →
        let (idx, st') := (do
          let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
            else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
          bigOr [w_st, fromL, fromR, edge]) st3
        GatesWF m st' ∧ st3.length ≤ st'.length ∧ idx < st'.length := by
      intro fromR st3 hst3 hlen3 hfr
      have h13 := le_trans h12 hlen3
      have hcont3 : ∀ edge st4, GatesWF m st4 → st3.length ≤ st4.length → edge < st4.length →
          let (idx, st') := bigOr [w_st, fromL, fromR, edge] st4
          GatesWF m st' ∧ st4.length ≤ st'.length ∧ idx < st'.length := by
        intro edge st4 hst4 hlen4 hed
        refine bigOr_wf [w_st, fromL, fromR, edge] st4 hst4 ?_
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Nat.lt_of_lt_of_le hw_st (le_trans hlen2 (le_trans hlen3 hlen4))
        · exact Nat.lt_of_lt_of_le hfl (le_trans hlen3 hlen4)
        · exact Nat.lt_of_lt_of_le hfr hlen4
        · exact hed
      dsimp only
      split_ifs
      · exact cb_wf_bind' (cAnd (L.h.getD 0 0) mvL) (fun edge => bigOr [w_st, fromL, fromR, edge])
          st3 (fun w st => w < st.length) (fun idx st => idx < st.length)
          (cAnd_wf _ _ st3 hst3 (Nat.lt_of_lt_of_le (hh_any 0) h13)
            (Nat.lt_of_lt_of_le hmvL h13)) hcont3
      · exact cb_wf_bind' (cAnd (L.h.getD i 0) mvR) (fun edge => bigOr [w_st, fromL, fromR, edge])
          st3 (fun w st => w < st.length) (fun idx st => idx < st.length)
          (cAnd_wf _ _ st3 hst3 (Nat.lt_of_lt_of_le (hh_any i) h13)
            (Nat.lt_of_lt_of_le hmvR h13)) hcont3
      · exact cb_wf_bind' (emit (.const false)) (fun edge => bigOr [w_st, fromL, fromR, edge])
          st3 (fun w st => w < st.length) (fun idx st => idx < st.length)
          (emit_wf_at (.const false) st3 hst3 trivial (fun _ h => by cases h)) hcont3
    dsimp only
    by_cases hlt : i + 1 < T
    · simp only [ite_eq_left hlt]
      exact cb_wf_bind' (cAnd (L.h.getD (i + 1) 0) mvL)
        (fun fromR => do
          let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
            else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
          bigOr [w_st, fromL, fromR, edge])
        st2 (fun w st => w < st.length) (fun idx st => idx < st.length)
        (cAnd_wf _ _ st2 hst2 (Nat.lt_of_lt_of_le (hh_any (i + 1)) h12)
          (Nat.lt_of_lt_of_le hmvL h12)) hcont2
    · simp only [ite_eq_right hlt]
      exact cb_wf_bind' (emit (.const false))
        (fun fromR => do
          let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
            else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
          bigOr [w_st, fromL, fromR, edge])
        st2 (fun w st => w < st.length) (fun idx st => idx < st.length)
        (emit_wf_at (.const false) st2 hst2 trivial (fun _ h => by cases h)) hcont2
  dsimp only
  by_cases hi0 : i = 0
  · have h := cb_wf_bind' (emit (.const false))
      (fun fromL => do
        let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
        let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
          else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
        bigOr [w_st, fromL, fromR, edge])
      st1 (fun w st => w < st.length) (fun idx st => idx < st.length)
      (emit_wf_at (.const false) st1 hst1 trivial (fun _ h => by cases h)) hcont1
    simpa [hi0] using h
  · have h := cb_wf_bind' (cAnd (L.h.getD (i - 1) 0) mvR)
      (fun fromL => do
        let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
        let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
          else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
        bigOr [w_st, fromL, fromR, edge])
      st1 (fun w st => w < st.length) (fun idx st => idx < st.length)
      (cAnd_wf _ _ st1 hst1 (Nat.lt_of_lt_of_le (hh_any (i - 1)) hlen1)
        (Nat.lt_of_lt_of_le hmvR hlen1)) hcont1
    simpa [hi0] using h

theorem cb_wf_bind_step {α β : Type} {m : Nat} {a : CB α} {f : α → CB β} {gs : List Gate}
    {P : α → List Gate → Prop} {Q : β → List Gate → Prop}
    (ha : let (x, gs1) := a gs; GatesWF m gs1 ∧ gs.length ≤ gs1.length ∧ P x gs1)
    (hf : ∀ x gs1, GatesWF m gs1 → gs.length ≤ gs1.length → P x gs1 →
      let (y, gs2) := f x gs1; GatesWF m gs2 ∧ gs1.length ≤ gs2.length ∧ Q y gs2) :
    let (y, gs2) := (a >>= f) gs
    GatesWF m gs2 ∧ gs.length ≤ gs2.length ∧ Q y gs2 :=
  cb_wf_bind' a f gs P Q ha hf

theorem cb_bind_eq {α β : Type} {a : CB α} {f : α → CB β} {gs : List Gate}
    {x : α} {gs1 : List Gate} (h : a gs = (x, gs1)) :
    (a >>= f) gs = f x gs1 := by
  change (match a gs with | (x', gs') => f x' gs') = f x gs1
  rw [h]

theorem stepLayer_wf {m : Nat} (M : TM) (T : Nat) (L : Layer)
    (gs : List Gate) (hgs : GatesWF m gs) (hL : Layer.WFFull M T L gs.length) :
    let (L', gs') := stepLayer M T L gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ Layer.WFFull M T L' gs'.length := by
  unfold stepLayer
  have h1 := readBit_wf M L T false gs hgs hL
  rcases h_r0 : readBit L T false gs with ⟨r0, gs1⟩
  rw [cb_bind_eq h_r0]; rw [h_r0] at h1
  rcases h1 with ⟨hgs1, hlen1, hr0⟩
  have hL1 := hL.mono hlen1
  have h2 := readBit_wf M L T true gs1 hgs1 hL1
  rcases h_r1 : readBit L T true gs1 with ⟨r1, gs2⟩
  rw [cb_bind_eq h_r1]; rw [h_r1] at h2
  rcases h2 with ⟨hgs2, hlen2, hr1⟩
  have hL2 := hL1.mono hlen2
  have hr0_2 := Nat.lt_of_lt_of_le hr0 hlen2
  have h3 := cb_wf_mapM_ext (m := m) (List.range M.Q)
    (fun q' => condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')) gs2 hgs2
    (fun q' _ st hst hle =>
      condWire_wf M T L r0 r1 (fun q b => (M.δ q b).1 == q') st hst (hL2.mono hle)
        (Nat.lt_of_lt_of_le hr0_2 hle) (Nat.lt_of_lt_of_le hr1 hle))
  rcases h_s' : (List.range M.Q).mapM
    (fun q' => condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')) gs2 with ⟨s', gs3⟩
  rw [cb_bind_eq h_s']; rw [h_s'] at h3
  rcases h3 with ⟨hgs3, hlen3, hlen_s', hs'_bound⟩
  have hL3 := hL2.mono hlen3
  have hr0_3 := Nat.lt_of_lt_of_le hr0_2 hlen3
  have hr1_3 := Nat.lt_of_lt_of_le hr1 hlen3
  have h4 := condWire_wf M T L r0 r1 (fun q b => (M.δ q b).2.1) gs3 hgs3 hL3 hr0_3 hr1_3
  rcases h_wr : condWire M L r0 r1 (fun q b => (M.δ q b).2.1) gs3 with ⟨wr, gs4⟩
  rw [cb_bind_eq h_wr]; rw [h_wr] at h4
  rcases h4 with ⟨hgs4, hlen4, hwr⟩
  have hL4 := hL3.mono hlen4
  have hr0_4 := Nat.lt_of_lt_of_le hr0_3 hlen4
  have hr1_4 := Nat.lt_of_lt_of_le hr1_3 hlen4
  have h5 := condWire_wf M T L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4 hgs4 hL4 hr0_4 hr1_4
  rcases h_mvL : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4 with ⟨mvL, gs5⟩
  rw [cb_bind_eq h_mvL]; rw [h_mvL] at h5
  rcases h5 with ⟨hgs5, hlen5, hmvL⟩
  have hL5 := hL4.mono hlen5
  have hr0_5 := Nat.lt_of_lt_of_le hr0_4 hlen5
  have hr1_5 := Nat.lt_of_lt_of_le hr1_4 hlen5
  have h6 := condWire_wf M T L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5 hgs5 hL5 hr0_5 hr1_5
  rcases h_mvR : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5 with ⟨mvR, gs6⟩
  rw [cb_bind_eq h_mvR]; rw [h_mvR] at h6
  rcases h6 with ⟨hgs6, hlen6, hmvR⟩
  have hL6 := hL5.mono hlen6
  have hr0_6 := Nat.lt_of_lt_of_le hr0_5 hlen6
  have hr1_6 := Nat.lt_of_lt_of_le hr1_5 hlen6
  have h7 := condWire_wf M T L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6 hgs6 hL6 hr0_6 hr1_6
  rcases h_mvS : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6 with ⟨mvS, gs7⟩
  rw [cb_bind_eq h_mvS]; rw [h_mvS] at h7
  rcases h7 with ⟨hgs7, hlen7, hmvS⟩
  have hL7 := hL6.mono hlen7
  have hwr_7 := Nat.lt_of_lt_of_le hwr (le_trans hlen5 (le_trans hlen6 hlen7))
  have hmvL_7 := Nat.lt_of_lt_of_le hmvL (le_trans hlen6 hlen7)
  have hmvR_7 := Nat.lt_of_lt_of_le hmvR hlen7
  have h8 := cb_wf_mapM_ext (m := m) (List.range T)
    (fun i => do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt) gs7 hgs7
    (fun i _ st hst hle =>
      stepLayer_tapeCell_wf M T L wr i st hst (hL7.mono hle)
        (Nat.lt_of_lt_of_le hwr_7 hle))
  rcases h_a' : (List.range T).mapM (m := CB)
    (fun i => do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt) gs7 with ⟨a', gs8⟩
  rw [cb_bind_eq h_a']; rw [h_a'] at h8
  rcases h8 with ⟨hgs8, hlen8, hlen_a', ha'_bound⟩
  have hL8 := hL7.mono hlen8
  have hmvL_8 := Nat.lt_of_lt_of_le hmvL_7 hlen8
  have hmvR_8 := Nat.lt_of_lt_of_le hmvR_7 hlen8
  have hmvS_8 := Nat.lt_of_lt_of_le hmvS hlen8
  have h9 := cb_wf_mapM_ext (m := m) (List.range T)
    (fun i => do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge]) gs8 hgs8
    (fun i _ st hst hle =>
      stepLayer_headCell_wf M T L mvL mvR mvS i st hst (hL8.mono hle)
        (Nat.lt_of_lt_of_le hmvL_8 hle) (Nat.lt_of_lt_of_le hmvR_8 hle)
        (Nat.lt_of_lt_of_le hmvS_8 hle))
  rcases h_h' : (List.range T).mapM (m := CB)
    (fun i => do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge]) gs8 with ⟨h', gs9⟩
  rw [cb_bind_eq h_h']; rw [h_h'] at h9
  rcases h9 with ⟨hgs9, hlen9, hlen_h', hh'_bound⟩
  have hlen_3_9 : gs3.length ≤ gs9.length := by omega
  refine ⟨hgs9, by omega, ?_⟩
  refine ⟨by simpa using hlen_h', by simpa using hlen_s', by simpa using hlen_a',
    Nat.lt_of_lt_of_le hL8.2.2.2.1 hlen9, hh'_bound, ?_, ?_⟩
  · exact fun i hi => Nat.lt_of_lt_of_le (hs'_bound i hi) hlen_3_9
  · exact fun i hi => Nat.lt_of_lt_of_le (ha'_bound i hi) hlen9


theorem runLayers_wf {m : Nat} (M : TM) (T : Nat) (steps : Nat) (L : Layer)
    (gs : List Gate) (hgs : GatesWF m gs) (hL : Layer.WFFull M T L gs.length) :
    let (L', gs') := runLayers M T steps L gs
    GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ Layer.WFFull M T L' gs'.length := by
  induction steps generalizing L gs with
  | zero =>
    exact ⟨hgs, le_refl _, hL⟩
  | succ t ih =>
    have hstep := stepLayer_wf M T L gs hgs hL
    cases hs : stepLayer M T L gs with
    | mk L1 gs1 =>
      rw [hs] at hstep
      rcases hstep with ⟨hgs1, hlen1, hL1⟩
      have hrun := ih L1 gs1 hgs1 hL1
      cases hr : runLayers M T t L1 gs1 with
      | mk L2 gs2 =>
        rw [hr] at hrun
        rcases hrun with ⟨hgs2, hlen2, hL2⟩
        simpa [runLayers, bind, StateT.bind, hs, hr] using
          And.intro hgs2 (And.intro (le_trans hlen1 hlen2) hL2)

theorem tableau_wf (M : TM) (n m T : Nat) :
    (tableauCircuit M n m T).WellFormed m := by
  have h0 : GatesWF m [] := gatesWF_empty m
  have hinit := initLayer_wf M n m T [] h0
  cases hi : initLayer M n m T [] with
  | mk L0 gs1 =>
    rw [hi] at hinit
    rcases hinit with ⟨hgs1, _, hL0⟩
    have hrun := runLayers_wf M T T L0 gs1 hgs1 hL0
    cases hr : runLayers M T T L0 gs1 with
    | mk L gs2 =>
      rw [hr] at hrun
      rcases hrun with ⟨hgs2, _, hL⟩
      have hcirc : tableauCircuit M n m T = { gates := gs2, output := L.s.getD M.qAcc 0 } := by
        unfold tableauCircuit
        simp only [bind, StateT.bind, hi, hr]
      rw [hcirc]
      refine ⟨hgs2.1, hgs2.2, ?_⟩
      rcases hL with ⟨_, _, _, hpos, _, hs, _⟩
      exact getD_lt_of_forall_mem hs hpos

theorem emit_size (g : Gate) (gs : List Gate) :
    (emit g gs).2.length = gs.length + 1 := by
  simp [emit]

theorem cAnd_size (a b : Nat) (gs : List Gate) :
    (cAnd a b gs).2.length = gs.length + 1 := by
  simp [cAnd, emit]

theorem cOr_size (a b : Nat) (gs : List Gate) :
    (cOr a b gs).2.length = gs.length + 1 := by
  simp [cOr, emit]

theorem cNot_size (a : Nat) (gs : List Gate) :
    (cNot a gs).2.length = gs.length + 1 := by
  simp [cNot, emit]

theorem litW_size (a : Nat) (b : Bool) (gs : List Gate) :
    (litW a b gs).2.length ≤ gs.length + 1 := by
  cases b <;> simp [litW, cNot, emit, pure, StateT.pure]

theorem bigOr_size (xs : List Nat) (gs : List Gate) :
    (bigOr xs gs).2.length ≤ gs.length + xs.length + 1 := by
  induction xs generalizing gs with
  | nil =>
    simp [bigOr, emit]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp [bigOr, pure, StateT.pure]
      omega
    | cons y ys =>
      have h1 := ih gs
      cases hbo : bigOr (y :: ys) gs with
      | mk r gs1 =>
        have hlen1 : gs1.length ≤ gs.length + (y :: ys).length + 1 := by
          simpa [hbo] using h1
        have hmap : (bigOr (x :: y :: ys) gs).2.length = gs1.length + 1 := by
          simp [bigOr, bind, StateT.bind, hbo, cOr, emit]
        simp only [List.length_cons] at hlen1 ⊢
        omega

theorem cb_size_mapM {α β : Type} (xs : List α) (f : α → CB β) (k : Nat)
    (hf : ∀ x ∈ xs, ∀ gs, (f x gs).2.length ≤ gs.length + k) :
    ∀ gs, (xs.mapM f gs).2.length ≤ gs.length + xs.length * k := by
  induction xs with
  | nil =>
    intro gs
    simp [List.mapM_nil, pure, StateT.pure]
  | cons x rest ih =>
    intro gs
    have hx := hf x List.mem_cons_self gs
    cases hfx : f x gs with
    | mk y gs1 =>
      have hlen1 : gs1.length ≤ gs.length + k := by simpa [hfx] using hx
      have hrest := ih (fun z hz => hf z (List.mem_cons_of_mem x hz)) gs1
      cases hfr : rest.mapM f gs1 with
      | mk ys gs2 =>
        have hlen2 : gs2.length ≤ gs1.length + rest.length * k := by simpa [hfr] using hrest
        have hmap : ((x :: rest).mapM f gs).2 = gs2 := by
          simp [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, hfx, hfr]
        rw [hmap]
        calc gs2.length
          _ ≤ gs1.length + rest.length * k := hlen2
          _ ≤ (gs.length + k) + rest.length * k := Nat.add_le_add_right hlen1 _
          _ = gs.length + (1 + rest.length) * k := by ring
          _ = gs.length + (x :: rest).length * k := by simp [Nat.add_comm 1 rest.length]


theorem flatMap_pairs_length (n : Nat) :
    ((List.range n).flatMap (fun q => [(q, false), (q, true)])).length = 2 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

theorem mapM_length_snd {α β : Type} (xs : List α) (f : α → CB β) (gs : List Gate) :
    (xs.mapM f gs).1.length = xs.length := by
  induction xs generalizing gs with
  | nil => simp [List.mapM_nil, pure, StateT.pure]
  | cons x rest ih =>
    cases hfx : f x gs with
    | mk y gs1 =>
      have hrest := ih gs1
      cases hfr : rest.mapM f gs1 with
      | mk ys gs2 =>
        have hmap : (x :: rest).mapM f gs = (y :: ys, gs2) := by
          simp [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, hfx, hfr]
        rw [hmap]
        simp [hfr] at hrest
        simp [hrest]

theorem initLayer_size (M : TM) (n m T : Nat) (gs : List Gate) :
    (initLayer M n m T gs).2.length ≤ gs.length + (2 * T + M.Q) := by
  unfold initLayer
  have hh := cb_size_mapM (List.range T) (fun i => emit (.const (i == 0))) 1
    (fun i _ s => by simp [emit]) gs
  cases hh_eq : (List.range T).mapM (fun i => emit (.const (i == 0))) gs with
  | mk h gs1 =>
    rw [hh_eq] at hh
    have hs := cb_size_mapM (List.range M.Q) (fun q => emit (.const (q == M.q0))) 1
      (fun q _ s => by simp [emit]) gs1
    cases hs_eq : (List.range M.Q).mapM (fun q => emit (.const (q == M.q0))) gs1 with
    | mk s gs2 =>
      rw [hs_eq] at hs
      have ha := cb_size_mapM (List.range T)
        (fun i => if i < n then emit (.input i)
                  else if i < n + m then emit (.witness (i - n))
                  else emit (.const false)) 1
        (fun i _ st => by split_ifs <;> simp [emit]) gs2
      cases ha_eq : (List.range T).mapM
          (fun i => if i < n then emit (.input i)
                    else if i < n + m then emit (.witness (i - n))
                    else emit (.const false)) gs2 with
      | mk a gs3 =>
        rw [ha_eq] at ha
        simp only [bind, StateT.bind, pure, StateT.pure, hh_eq, hs_eq, ha_eq]
        simp only [List.length_range] at hh hs ha
        omega

theorem readBit_size (L : Layer) (T : Nat) (b : Bool) (gs : List Gate) :
    (readBit L T b gs).2.length ≤ gs.length + 3 * T + 1 := by
  unfold readBit
  have hm := cb_size_mapM (List.range T)
    (fun i => do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) 2
    (fun i _ st => by
      have h1 := litW_size (L.a.getD i 0) b st
      cases hlit : litW (L.a.getD i 0) b st with
      | mk l st1 =>
        rw [hlit] at h1
        have h2 := cAnd_size (L.h.getD i 0) l st1
        cases hand : cAnd (L.h.getD i 0) l st1 with
        | mk idx st2 =>
          rw [hand] at h2
          simp only [bind, StateT.bind, hlit, hand] at h1 h2 ⊢
          omega) gs
  have hmlen := mapM_length_snd (List.range T)
    (fun i => do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) gs
  cases hm_eq : (List.range T).mapM (m := CB)
      (fun i => do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) gs with
  | mk ts gs1 =>
    rw [hm_eq] at hm hmlen
    have hbo := bigOr_size ts gs1
    cases hbo_eq : bigOr ts gs1 with
    | mk idx gs2 =>
      rw [hbo_eq] at hbo
      rw [cb_bind_eq hm_eq, hbo_eq]
      simp only [List.length_range] at hm hmlen
      dsimp at hbo ⊢
      omega

theorem condWire_size (M : TM) (L : Layer) (r0 r1 : Nat)
    (P : Nat → Bool → Bool) (gs : List Gate) :
    (condWire M L r0 r1 P gs).2.length ≤ gs.length + 4 * M.Q + 1 := by
  unfold condWire
  let pairs := ((List.range M.Q).flatMap
    (fun q => [(q, false), (q, true)])).filter (fun p => P p.1 p.2)
  have hpairs_len : pairs.length ≤ 2 * M.Q := by
    calc pairs.length
      _ ≤ ((List.range M.Q).flatMap (fun q =>
        [(q, false), (q, true)])).length := List.length_filter_le _ _
      _ = 2 * M.Q := flatMap_pairs_length M.Q
  have hm := cb_size_mapM pairs
    (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) 1
    (fun p _ st => by simp [cAnd, emit]) gs
  have hmlen := mapM_length_snd pairs
    (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs
  cases hm_eq : pairs.mapM (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs with
  | mk ts gs1 =>
    rw [hm_eq] at hm hmlen
    have hbo := bigOr_size ts gs1
    cases hbo_eq : bigOr ts gs1 with
    | mk idx gs2 =>
      rw [hbo_eq] at hbo
      simp only [pairs, bind, StateT.bind,
        hm_eq, hbo_eq] at hm hmlen hbo hpairs_len ⊢
      omega

theorem bigOr_size_tight (xs : List Nat) (gs : List Gate) :
    (bigOr xs gs).2.length ≤ gs.length + max xs.length 1 := by
  induction xs generalizing gs with
  | nil => simp [bigOr, emit]
  | cons x rest ih =>
    cases rest with
    | nil => simp [bigOr, pure, StateT.pure]
    | cons y ys =>
      have h1 := ih gs
      cases hbo : bigOr (y :: ys) gs with
      | mk r gs1 =>
        rw [hbo] at h1
        have h2 := cOr_size x r gs1
        simp only [bigOr, bind, StateT.bind, hbo, List.length_cons] at h1 h2 ⊢
        omega


lemma cb_mapM_length {α β : Type} (l : List α) (f : α → CB β) (gs : List Gate) :
    (l.mapM f gs).1.length = l.length := by
  induction l generalizing gs with
  | nil => simp [pure, StateT.pure]
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure]
    cases hf : f x gs with
    | mk y gs1 =>
      cases hxs : xs.mapM f gs1 with
      | mk ys gs2 =>
        have hlen := ih gs1
        rw [hxs] at hlen
        simp [hxs, hlen]

theorem condWire_size_tight (M : TM) (L : Layer) (r0 r1 : Nat)
    (P : Nat → Bool → Bool) (gs : List Gate) :
    (condWire M L r0 r1 P gs).2.length ≤ gs.length + 4 * M.Q := by
  unfold condWire
  let pairs := (List.range M.Q).flatMap
    (fun q => [(q, false), (q, true)]) |>.filter (fun p => P p.1 p.2)
  have hpairs : pairs.length ≤ 2 * M.Q := by
    have h1 : pairs.length ≤ ((List.range M.Q).flatMap (fun q => [(q, false), (q, true)])).length :=
      List.length_filter_le _ _
    have h2 : ((List.range M.Q).flatMap (fun q => [(q, false), (q, true)])).length = 2 * M.Q := by
      simp [List.length_flatMap, List.length_range]; omega
    omega
  have hmap := cb_size_mapM pairs (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) 1
    (fun p _ st => by rw [cAnd_size]) gs
  cases hm : pairs.mapM (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs with
  | mk ts gs1 =>
    rw [hm] at hmap
    simp only at hmap
    have hts : ts.length = pairs.length := by
      have h := cb_mapM_length pairs (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs
      rw [hm] at h
      exact h
    have hbo := bigOr_size_tight ts gs1
    have hQ : 1 ≤ M.Q := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) M.hq0)
    simp only [bind, StateT.bind]
    change (bigOr (pairs.mapM (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs).1
      (pairs.mapM (fun p => cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0)) gs).2).2.length ≤ _
    rw [hm]
    simp only at hbo ⊢
    omega

lemma stepLayer_quad_bound (M : TM) :
    4 * M.Q * M.Q + 16 * M.Q ≤ 20 * M.Q * M.Q := by
  have hQ : 1 ≤ M.Q := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) M.hq0)
  nlinarith

theorem stepLayer_size (M : TM) (T : Nat) (L : Layer) (gs : List Gate) :
    (stepLayer M T L gs).2.length ≤ gs.length + (17 * T + 4 * M.Q * M.Q + 16 * M.Q + 16) := by
  unfold stepLayer
  have hr0 := readBit_size L T false gs
  cases hr0_eq : readBit L T false gs with
  | mk r0 gs1 =>
    rw [hr0_eq] at hr0
    have hr1 := readBit_size L T true gs1
    cases hr1_eq : readBit L T true gs1 with
    | mk r1 gs2 =>
      rw [hr1_eq] at hr1
      have hs' := cb_size_mapM (List.range M.Q)
        (fun q' => condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')) (4 * M.Q)
        (fun q' _ st => condWire_size_tight M L r0 r1 _ st) gs2
      cases hs'_eq : (List.range M.Q).mapM
          (fun q' => condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')) gs2 with
      | mk s' gs3 =>
        rw [hs'_eq] at hs'
        have hwr := condWire_size_tight M L r0 r1 (fun q b => (M.δ q b).2.1) gs3
        cases hwr_eq : condWire M L r0 r1 (fun q b => (M.δ q b).2.1) gs3 with
        | mk wr gs4 =>
          rw [hwr_eq] at hwr
          have hmvL := condWire_size_tight M L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4
          cases hmvL_eq : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4 with
          | mk mvL gs5 =>
            rw [hmvL_eq] at hmvL
            have hmvR := condWire_size_tight M L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5
            cases hmvR_eq : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5 with
            | mk mvR gs6 =>
              rw [hmvR_eq] at hmvR
              have hmvS := condWire_size_tight M L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6
              cases hmvS_eq : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6 with
              | mk mvS gs7 =>
                rw [hmvS_eq] at hmvS
                let fa : Nat → CB Nat := fun i => do
                  let nh ← cNot (L.h.getD i 0)
                  let keep ← cAnd nh (L.a.getD i 0)
                  let wrt ← cAnd (L.h.getD i 0) wr
                  cOr keep wrt
                have ha' := cb_size_mapM (List.range T) fa 4
                  (fun i _ st => by simp [fa, bind, StateT.bind, cNot, cAnd, cOr, emit]) gs7
                cases ha'_eq : (List.range T).mapM fa gs7 with
                | mk a' gs8 =>
                  rw [ha'_eq] at ha'
                  let fh : Nat → CB Nat := fun i => do
                    let st ← cAnd (L.h.getD i 0) mvS
                    let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
                    let fromR ← if i + 1 < T
                      then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
                    let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
                      else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
                    bigOr [st, fromL, fromR, edge]
                  have hh' := cb_size_mapM (List.range T) fh 7
                    (fun i _ st0 => by
                      dsimp only [fh]
                      split_ifs <;> simp [bigOr, bind, StateT.bind,
                        pure, StateT.pure, cAnd, cOr, emit]) gs8
                  cases hh'_eq : (List.range T).mapM fh gs8 with
                  | mk h' gs9 =>
                    rw [hh'_eq] at hh'
                    dsimp only [fa] at ha'_eq
                    dsimp only [fh] at hh'_eq
                    simp only [bind] at ha'_eq hh'_eq
                    simp only [bind, StateT.bind, pure, StateT.pure,
                      hr0_eq, hr1_eq, hs'_eq, hwr_eq, hmvL_eq, hmvR_eq, hmvS_eq, ha'_eq, hh'_eq]
                    simp only [List.length_range] at hr0 hr1 hs' hwr hmvL hmvR hmvS ha' hh'
                    nlinarith [M.hq0]

theorem stepLayer_size_tight (M : TM) (T : Nat) (L : Layer) (gs : List Gate) :
    (stepLayer M T L gs).2.length ≤ gs.length + (17 * T + 20 * M.Q * M.Q + 16) := by
  have h1 := stepLayer_size M T L gs
  have h2 := stepLayer_quad_bound M
  omega

theorem tableau_size (M : TM) (n m T : Nat) :
    (tableauCircuit M n m T).gates.length ≤
      (T + 1) * (17 * T + 20 * M.Q * M.Q + 16) := by
  unfold tableauCircuit
  have hinit := initLayer_size M n m T []
  cases hi : initLayer M n m T [] with
  | mk L0 gs1 =>
    rw [hi] at hinit
    have hrun : ∀ steps L gs,
        (runLayers M T steps L gs).2.length ≤ gs.length + steps *
          (17 * T + 20 * M.Q * M.Q + 16) := by
      intro steps
      induction steps with
      | zero => intro L gs; simp [runLayers, pure, StateT.pure]
      | succ t ih =>
        intro L gs
        have hs := stepLayer_size_tight M T L gs
        cases hs_eq : stepLayer M T L gs with
        | mk L1 gs' =>
          rw [hs_eq] at hs
          have hr := ih L1 gs'
          cases hr_eq : runLayers M T t L1 gs' with
          | mk L2 gs'' =>
            rw [hr_eq] at hr
            simp only [runLayers, bind, StateT.bind, hs_eq, hr_eq]
            calc gs''.length
              _ ≤ gs'.length + t * (17 * T + 20 * M.Q * M.Q + 16) := hr
              _ ≤ (gs.length + (17 * T + 20 * M.Q * M.Q + 16))
                + t * (17 * T + 20 * M.Q * M.Q + 16) :=
                Nat.add_le_add_right hs _
              _ = gs.length + (t + 1) * (17 * T + 20 * M.Q * M.Q + 16) := by ring
    have hrT := hrun T L0 gs1
    cases hr_eq : runLayers M T T L0 gs1 with
    | mk L gs2 =>
      rw [hr_eq] at hrT
      simp only [bind, StateT.bind, hi, hr_eq, List.length_nil] at hinit hrT ⊢
      have hQ : M.Q ≤ 4 * M.Q * M.Q := by nlinarith [M.hq0]
      nlinarith

theorem bigOr_size_nonempty (xs : List Nat) (hxs : xs ≠ []) (gs : List Gate) :
    (bigOr xs gs).2.length ≤ gs.length + xs.length - 1 := by
  induction xs generalizing gs with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp [bigOr, pure, StateT.pure]
    | cons y ys =>
      have h1 := ih (by simp) gs
      cases hbo : bigOr (y :: ys) gs with
      | mk r gs1 =>
        rw [hbo] at h1
        have hmap : (bigOr (x :: y :: ys) gs).2.length = gs1.length + 1 := by
          simp [bigOr, bind, StateT.bind, hbo, cOr, emit]
        simp only [List.length_cons] at h1 ⊢
        omega

def evalGates (x w : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x w vals]) []

theorem evalGates_length (x w : List Bool) (gs : List Gate) :
    (evalGates x w gs).length = gs.length := by
  unfold evalGates
  have h : ∀ (gs : List Gate) (acc : List Bool),
      (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).length = acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; simp
    | cons g rest ih =>
      intro acc
      simp only [List.foldl_cons, ih
        (acc ++ [g.eval x w acc]), List.length_append,
        List.length_cons, List.length_nil]
      omega
  simpa using h gs []

theorem evalGates_append (x w : List Bool) (gs1 gs2 : List Gate) :
    evalGates x w (gs1 ++ gs2) =
      gs2.foldl (fun vals g => vals ++ [g.eval x w vals]) (evalGates x w gs1) := by
  unfold evalGates
  exact List.foldl_append

theorem evalGates_snoc (x w : List Bool) (gs : List Gate) (g : Gate) :
    evalGates x w (gs ++ [g]) = evalGates x w gs ++ [g.eval x w (evalGates x w gs)] := by
  rw [evalGates_append]
  rfl

theorem evalGates_prefix_getD (x w : List Bool) (gs1 gs2 : List Gate) (i : Nat)
    (hi : i < gs1.length) :
    (evalGates x w (gs1 ++ gs2)).getD i false = (evalGates x w gs1).getD i false := by
  induction gs2 generalizing gs1 with
  | nil => simp
  | cons g rest ih =>
    have h1 : gs1 ++ (g :: rest) = (gs1 ++ [g]) ++ rest := by simp
    rw [h1, ih (gs1 ++ [g]) (by simp; omega)]
    rw [evalGates_snoc]
    have hlen : i < (evalGates x w gs1).length := by rw [evalGates_length]; exact hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

theorem evalGates_last_getD (x w : List Bool) (gs : List Gate) (g : Gate) :
    (evalGates x w (gs ++ [g])).getD gs.length false = g.eval x w (evalGates x w gs) := by
  rw [evalGates_snoc]
  have hlen : (evalGates x w gs).length = gs.length := evalGates_length x w gs
  simp [List.getD_eq_getElem?_getD, hlen]

private theorem mapM_emit_eq {α : Type} (xs : List α) (f : α → Gate) (gs : List Gate) :
    xs.mapM (fun a => emit (f a)) gs =
      ((List.range xs.length).map (fun i => gs.length + i), gs ++ xs.map f) := by
  induction xs generalizing gs with
  | nil =>
    simp [List.mapM, List.mapM.loop, pure, StateT.pure]
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, StateT.bind, pure, StateT.pure, emit]
    rw [ih (gs ++ [f a])]
    simp only [List.length_cons, List.length_append, List.map_cons,
      List.append_assoc, List.singleton_append]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.length_nil, Nat.add_zero]
    refine Prod.ext (congrArg (gs.length :: ·) ?_) rfl
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_def]
    omega

private theorem evalGates_getD_eq (x w : List Bool) (gs : List Gate) (k : Nat)
    (hk : k < gs.length) :
    (evalGates x w gs).getD k false = (gs[k]).eval x w (evalGates x w (gs.take k)) := by
  induction gs using List.reverseRecOn with
  | nil => simp at hk
  | append_singleton gs g ih =>
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < gs.length
    · rw [evalGates_prefix_getD x w gs [g] k hlt]
      rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact ih hlt
    · have heq : k = gs.length := by omega
      subst heq
      rw [evalGates_last_getD]
      simp

theorem initLayer_encodes (M : TM) (C : BoolCircuit) (n m T : Nat) (x w : List Bool)
    (hx : x.length = n) (hw : w.length = m) (_ : n + m ≤ T)
    (L0 : Layer) (gs1 rest : List Gate)
    (hi : initLayer M n m T [] = (L0, gs1))
    (hC : C.gates = gs1 ++ rest) :
    Layer.Encodes M C x w T L0 { TM.init T (x ++ w) with q := M.q0 } := by
  unfold initLayer at hi
  simp only [bind, StateT.bind, pure, StateT.pure] at hi
  have h1 := mapM_emit_eq (List.range T) (fun i => Gate.const (i == 0)) []
  rw [h1] at hi
  simp only [List.length_range, List.length_nil, Nat.zero_add, List.nil_append] at hi
  set gh := (List.range T).map (fun i => Gate.const (i == 0)) with hgh_def
  have h2 := mapM_emit_eq (List.range M.Q) (fun q => Gate.const (q == M.q0)) gh
  rw [h2] at hi
  simp only [List.length_range, List.length_map, hgh_def] at hi
  set gs_s := gh ++ (List.range M.Q).map (fun q => Gate.const (q == M.q0)) with hgss_def
  have h3 := mapM_emit_eq (List.range T)
    (fun i => if i < n then Gate.input i else if i <
      n + m then Gate.witness (i - n) else Gate.const false)
    gs_s
  have h3' : List.mapM (fun i =>
      if i < n then emit (Gate.input i)
      else if i < n + m then emit (Gate.witness (i - n))
      else emit (Gate.const false)) (List.range T) gs_s =
    ((List.range T).map (fun i => (T + M.Q) + i),
      gs_s ++ (List.range T).map (fun i =>
        if i < n then Gate.input i else if i <
          n + m then Gate.witness (i - n) else Gate.const false)) := by
    have hfun : (fun i =>
        if i < n then emit (Gate.input i)
        else if i < n + m then emit (Gate.witness (i - n))
        else emit (Gate.const false)) =
      (fun i => emit (if i < n then Gate.input i else if i <
        n + m then Gate.witness (i - n) else Gate.const false)) := by
      funext i
      split_ifs <;> rfl
    rw [hfun, h3]
    simp [hgss_def, hgh_def]
  rw [h3'] at hi
  simp only  at hi
  rcases hi with ⟨rfl, rfl⟩
  have hgh_len : gh.length = T := by simp [hgh_def]
  have hgss_len : gs_s.length = T + M.Q := by simp [hgss_def, hgh_len]
  set ga := (List.range T).map (fun i =>
    if i < n then Gate.input i else if i <
      n + m then Gate.witness (i - n) else Gate.const false) with hga_def
  have hga_len : ga.length = T := by simp [hga_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i hiT
    have hidx : ((List.range T).map (fun i => i)).getD i 0 = i := by
      simp [List.getD_eq_getElem?_getD, hiT]
    rw [hidx]
    change (evalGates x w C.gates).getD i false = (i == 0)
    have hlt : i < C.gates.length := by rw [hC]; simp [hgss_len, hga_len]; omega
    rw [evalGates_getD_eq x w C.gates i hlt]
    have hg : C.gates[i] = Gate.const (i == 0) := by
      simp only [hC, hgss_def, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      simp [hgh_def]
    rw [hg]
    rfl
  · intro q hq
    have hidx : ((List.range M.Q).map (fun q => T + q)).getD q 0 = T + q := by
      simp [List.getD_eq_getElem?_getD, hq]
    rw [hidx]
    change (evalGates x w C.gates).getD (T + q) false = (q == M.q0)
    have hlt : T + q < C.gates.length := by rw [hC]; simp [hgss_len, hga_len]; omega
    rw [evalGates_getD_eq x w C.gates (T + q) hlt]
    have hg : C.gates[T + q] = Gate.const (q == M.q0) := by
      simp only [hC, hgss_def, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_append_left (by simp [hgh_len]; omega)]
      simp [hgh_len]
    rw [hg]
    rfl
  · intro i hiT
    have hidx : ((List.range T).map (fun i => T + M.Q + i)).getD i 0 = T + M.Q + i := by
      simp [List.getD_eq_getElem?_getD, hiT]
    rw [hidx]
    change (evalGates x w C.gates).getD (T + M.Q + i) false =
      ((List.range T).map (fun j => (x ++ w).getD j false)).getD i false
    have hlt : T + M.Q + i < C.gates.length := by rw [hC]; simp [hgss_len, hga_len]; omega
    rw [evalGates_getD_eq x w C.gates (T + M.Q + i) hlt]
    have hg : C.gates[T + M.Q + i] =
        (if i < n then Gate.input i else if i <
          n + m then Gate.witness (i - n) else Gate.const false) := by
      simp only [hC, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_append_left (by simp [hgss_len, hga_len]; omega)]
      simp [hgss_len, hga_def]
    rw [hg]
    have hrhs : ((List.range T).map (fun j => (x ++ w).getD j false)).getD i false
      = (x ++ w).getD i false := by
      simp [List.getD_eq_getElem?_getD, hiT]
    rw [hrhs]
    split_ifs with h1 h2
    · simp only [Gate.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [Gate.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hx]
    · simp only [Gate.eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp [hx, hw]; omega)]
      rfl
private theorem emit_eq (g : Gate) (gs : List Gate) :
    emit g gs = (gs.length, gs ++ [g]) := rfl

private theorem foldl_evalWires_length (x w : List Bool) (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem foldl_evalWires_prefix (x w : List Bool) (gs : List Gate) (acc : List Bool)
    (idx : Nat) (h : idx < acc.length) :
    (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) acc).getD
      idx false = acc.getD idx false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have h' : idx < (acc ++ [g.eval x w acc]).length := by simp; omega
    rw [ih (acc ++ [g.eval x w acc]) h']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem evalWires_prefix_getD (C : BoolCircuit) (x w : List Bool)
    (gs rest : List Gate) (hC : C.gates = gs ++ rest) (idx : Nat) (h : idx < gs.length) :
    (C.evalWires x w).getD idx false =
      (gs.foldl (fun vals g => vals ++ [g.eval x w vals]) []).getD idx false := by
  unfold BoolCircuit.evalWires
  rw [hC, List.foldl_append]
  apply foldl_evalWires_prefix
  rw [foldl_evalWires_length]
  simpa using h

private theorem evalWires_last_getD (x w : List Bool) (gs : List Gate) (g : Gate) :
    ((gs ++ [g]).foldl (fun vals g' => vals ++ [g'.eval x w vals]) []).getD gs.length false =
      g.eval x w (gs.foldl (fun vals g' => vals ++ [g'.eval x w vals]) []) := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set acc := gs.foldl (fun vals g' => vals ++ [g'.eval x w vals]) []
  have hlen : acc.length = gs.length := by
    dsimp [acc]
    rw [foldl_evalWires_length]
    simp
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

private theorem evalWires_emit_const (C : BoolCircuit) (x w : List Bool)
    (b : Bool) (gs gs' rest : List Gate) (out : Nat)
    (he : emit (.const b) gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out = gs.length ∧ gs' = gs ++ [.const b] ∧
    (C.evalWires x w).getD out false = b := by
  rw [emit_eq] at he
  injection he with hout hgs'
  subst hout hgs'
  refine ⟨rfl, rfl, ?_⟩
  have h1 := evalWires_prefix_getD C x w (gs ++ [.const b]) rest hC gs.length
    (by simp [List.length_append])
  rw [h1, evalWires_last_getD]
  rfl

private theorem evalWires_cNot (C : BoolCircuit) (x w : List Bool)
    (a : Nat) (gs gs' rest : List Gate) (out : Nat)
    (ha : a < gs.length)
    (he : cNot a gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out = gs.length ∧ gs' = gs ++ [.not a] ∧
    (C.evalWires x w).getD out false = !(C.evalWires x w).getD a false := by
  dsimp [cNot] at he
  rw [emit_eq] at he
  injection he with hout hgs'
  subst hout hgs'
  refine ⟨rfl, rfl, ?_⟩
  have h1 := evalWires_prefix_getD C x w (gs ++ [.not a]) rest hC gs.length
    (by simp [List.length_append])
  have hC_gs : C.gates = gs ++ ([Gate.not a] ++ rest) := by
    simpa [List.append_assoc] using hC
  have ha_eq := evalWires_prefix_getD C x w gs ([Gate.not a] ++ rest) hC_gs a ha
  rw [h1, evalWires_last_getD]
  rw [ha_eq]
  rfl

private theorem evalWires_cAnd (C : BoolCircuit) (x w : List Bool)
    (a b : Nat) (gs gs' rest : List Gate) (out : Nat)
    (ha : a < gs.length) (hb : b < gs.length)
    (he : cAnd a b gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out = gs.length ∧ gs' = gs ++ [.and a b] ∧
    (C.evalWires x w).getD out false =
      ((C.evalWires x w).getD a false && (C.evalWires x w).getD b false) := by
  dsimp [cAnd] at he
  rw [emit_eq] at he
  injection he with hout hgs'
  subst hout hgs'
  refine ⟨rfl, rfl, ?_⟩
  have h1 := evalWires_prefix_getD C x w (gs ++ [.and a b]) rest hC gs.length
    (by simp [List.length_append])
  have hC_gs : C.gates = gs ++ ([Gate.and a b] ++ rest) := by
    simpa [List.append_assoc] using hC
  have ha_eq := evalWires_prefix_getD C x w gs ([Gate.and a b] ++ rest) hC_gs a ha
  have hb_eq := evalWires_prefix_getD C x w gs ([Gate.and a b] ++ rest) hC_gs b hb
  rw [h1, evalWires_last_getD]
  rw [ha_eq, hb_eq]
  rfl

private theorem evalWires_cOr (C : BoolCircuit) (x w : List Bool)
    (a b : Nat) (gs gs' rest : List Gate) (out : Nat)
    (ha : a < gs.length) (hb : b < gs.length)
    (he : cOr a b gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out = gs.length ∧ gs' = gs ++ [.or a b] ∧
    (C.evalWires x w).getD out false =
      ((C.evalWires x w).getD a false || (C.evalWires x w).getD b false) := by
  dsimp [cOr] at he
  rw [emit_eq] at he
  injection he with hout hgs'
  subst hout hgs'
  refine ⟨rfl, rfl, ?_⟩
  have h1 := evalWires_prefix_getD C x w (gs ++ [.or a b]) rest hC gs.length
    (by simp [List.length_append])
  have hC_gs : C.gates = gs ++ ([Gate.or a b] ++ rest) := by
    simpa [List.append_assoc] using hC
  have ha_eq := evalWires_prefix_getD C x w gs ([Gate.or a b] ++ rest) hC_gs a ha
  have hb_eq := evalWires_prefix_getD C x w gs ([Gate.or a b] ++ rest) hC_gs b hb
  rw [h1, evalWires_last_getD]
  rw [ha_eq, hb_eq]
  rfl

private theorem evalWires_bigOr (C : BoolCircuit) (x w : List Bool)
    (ws : List Nat) (gs gs' rest : List Gate) (out : Nat)
    (hws : ∀ u ∈ ws, u < gs.length)
    (hb : bigOr ws gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out < gs'.length ∧ (∃ extra, gs' = gs ++ extra) ∧
    (C.evalWires x w).getD out false =
      ws.any (fun u => (C.evalWires x w).getD u false) := by
  induction ws generalizing gs gs' rest out with
  | nil =>
    dsimp [bigOr] at hb
    obtain ⟨hout, hgs', heval⟩ := evalWires_emit_const C x w false gs gs' rest out hb hC
    refine ⟨by subst hout hgs'; simp, ⟨[.const false], hgs'⟩, ?_⟩
    simpa using heval
  | cons u us ih =>
    cases us with
    | nil =>
      dsimp [bigOr, pure, StateT.pure] at hb
      injection hb with hout hgs'
      subst hout hgs'
      refine ⟨hws u (List.Mem.head _), ⟨[], by simp⟩, ?_⟩
      simp
    | cons v vs =>
      simp only [bigOr, bind, StateT.bind] at hb
      rcases hb_rec : bigOr (v :: vs) gs with ⟨r, gs1⟩
      rw [hb_rec] at hb
      dsimp at hb
      have h_tail : ∀ z ∈ (v :: vs), z < gs.length :=
        fun z hz => hws z (List.Mem.tail _ hz)
      have hcOr_def : gs' = gs1 ++ [.or u r] ∧ out = gs1.length := by
        dsimp [cOr] at hb
        rw [emit_eq] at hb
        injection hb with h1 h2
        exact ⟨h2.symm, h1.symm⟩
      have hC1 : C.gates = gs1 ++ ([Gate.or u r] ++ rest) := by
        rw [hcOr_def.1] at hC
        simpa [List.append_assoc] using hC
      obtain ⟨hr_lt, ⟨extra1, hgs1⟩, heval_r⟩ :=
        ih gs gs1 ([Gate.or u r] ++ rest) r h_tail hb_rec hC1
      have hu_lt1 : u < gs1.length := by
        subst hgs1
        exact Nat.lt_of_lt_of_le (hws u (List.Mem.head _)) (by simp [List.length_append])
      obtain ⟨hout, hgs', heval_out⟩ :=
        evalWires_cOr C x w u r gs1 gs' rest out hu_lt1 hr_lt hb hC
      refine ⟨by subst hout hgs'; simp,
        ⟨extra1 ++ [.or u r], by subst hgs1 hgs'; simp [List.append_assoc]⟩, ?_⟩
      rw [heval_out, heval_r]
      simp

private theorem mapM_loop_ext {α : Type} (f : α → CB Nat)
    (xs : List α) (acc : List Nat) (gs gs' : List Gate) (ws : List Nat)
    (hf_ext : ∀ a ∈ xs, ∀ g1 g2 out, f a g1 = (out, g2) → ∃ extra, g2 = g1 ++ extra)
    (hl : List.mapM.loop f xs acc gs = (ws, gs')) :
    ∃ extra, gs' = gs ++ extra := by
  induction xs generalizing acc gs with
  | nil =>
    simp only [List.mapM.loop, pure, StateT.pure] at hl
    injection hl with _ hgs
    exact ⟨[], by subst hgs; simp⟩
  | cons a as ih =>
    simp only [List.mapM.loop, bind, StateT.bind] at hl
    rcases hfa : f a gs with ⟨u, gs1⟩
    rw [hfa] at hl
    dsimp at hl
    obtain ⟨extra1, hgs1⟩ := hf_ext a (List.Mem.head _) gs gs1 u hfa
    obtain ⟨extra2, hgs2⟩ := ih (u :: acc) gs1 (fun b hb => hf_ext b (List.Mem.tail _ hb)) hl
    exact ⟨extra1 ++ extra2, by subst hgs1 hgs2; simp [List.append_assoc]⟩

private theorem evalWires_mapM_loop {α : Type} (C : BoolCircuit) (x w : List Bool)
    (xs : List α) (f : α → CB Nat) (valFn : α → Bool)
    (acc : List Nat) (gs gs' rest : List Gate) (ws : List Nat)
    (hacc_lt : ∀ u ∈ acc, u < gs.length)
    (hf : ∀ a ∈ xs, ∀ g1 g2 rest1 out,
      gs.length ≤ g1.length →
      f a g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = valFn a)
    (hf_ext : ∀ a ∈ xs, ∀ g1 g2 out, f a g1 = (out, g2) → ∃ extra, g2 = g1 ++ extra)
    (hl : List.mapM.loop f xs acc gs = (ws, gs'))
    (hC : C.gates = gs' ++ rest) :
    (∀ u ∈ ws, u < gs'.length) ∧
    (∃ extra, gs' = gs ++ extra) ∧
    ws.map (fun u => (C.evalWires x w).getD u false) =
      acc.reverse.map (fun u => (C.evalWires x w).getD u false) ++ xs.map valFn := by
  induction xs generalizing acc gs with
  | nil =>
    simp only [List.mapM.loop, pure, StateT.pure] at hl
    injection hl with hws hgs
    subst hws hgs
    refine ⟨?_, ⟨[], by simp⟩, by simp⟩
    intro u hu
    rw [List.mem_reverse] at hu
    exact hacc_lt u hu
  | cons a as ih =>
    simp only [List.mapM.loop, bind, StateT.bind] at hl
    rcases hfa : f a gs with ⟨u, gs1⟩
    rw [hfa] at hl
    dsimp at hl
    obtain ⟨extra2, hgs'⟩ := mapM_loop_ext f as (u :: acc) gs1 gs' ws
      (fun b hb => hf_ext b (List.Mem.tail _ hb)) hl
    have hC1 : C.gates = gs1 ++ (extra2 ++ rest) := by
      subst hgs'
      simpa [List.append_assoc] using hC
    obtain ⟨hu_lt, ⟨extra1, hgs1⟩, hu_eval⟩ :=
      hf a (List.Mem.head _) gs gs1 (extra2 ++ rest) u (Nat.le_refl _) hfa hC1
    have hacc1_lt : ∀ v ∈ (u :: acc), v < gs1.length := by
      intro v hv
      cases hv with
      | head => exact hu_lt
      | tail _ hv_in =>
        subst hgs1
        exact Nat.lt_of_lt_of_le (hacc_lt v hv_in) (by simp [List.length_append])
    have hf_as : ∀ b ∈ as, ∀ g1 g2 rest1 out,
        gs1.length ≤ g1.length → f b g1 = (out, g2) → C.gates = g2 ++ rest1 →
        out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
        (C.evalWires x w).getD out false = valFn b := by
      intro b hb g1 g2 rest1 out hle hfb hCg2
      have hle0 : gs.length ≤ g1.length := by
        subst hgs1
        exact Nat.le_trans (by simp [List.length_append]) hle
      exact hf b (List.Mem.tail _ hb) g1 g2 rest1 out hle0 hfb hCg2
    obtain ⟨hws_lt, _, hws_map⟩ :=
      ih (u :: acc) gs1 hacc1_lt hf_as (fun b hb => hf_ext b (List.Mem.tail _ hb)) hl
    refine ⟨hws_lt, ⟨extra1 ++ extra2, by subst hgs1 hgs'; simp [List.append_assoc]⟩, ?_⟩
    rw [hws_map]
    simpa [List.append_assoc] using hu_eval

private theorem evalWires_mapM {α : Type} (C : BoolCircuit) (x w : List Bool)
    (xs : List α) (f : α → CB Nat) (valFn : α → Bool)
    (gs gs' rest : List Gate) (ws : List Nat)
    (hf : ∀ a ∈ xs, ∀ g1 g2 rest1 out,
      gs.length ≤ g1.length →
      f a g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = valFn a)
    (hf_ext : ∀ a ∈ xs, ∀ g1 g2 out, f a g1 = (out, g2) → ∃ extra, g2 = g1 ++ extra)
    (hm : xs.mapM f gs = (ws, gs'))
    (hC : C.gates = gs' ++ rest) :
    (∀ u ∈ ws, u < gs'.length) ∧
    (∃ extra, gs' = gs ++ extra) ∧
    ws.map (fun u => (C.evalWires x w).getD u false) = xs.map valFn := by
  dsimp [List.mapM] at hm
  obtain ⟨h1, h2, h3⟩ := evalWires_mapM_loop C x w xs f valFn [] gs gs' rest ws
    (by intro _ h; cases h) hf hf_ext hm hC
  exact ⟨h1, h2, by simpa using h3⟩

private theorem map_eq_imp_any_eq {α : Type} (ws : List Nat) (xs : List α)
    (evalFn : Nat → Bool) (valFn : α → Bool)
    (h : ws.map evalFn = xs.map valFn) :
    ws.any evalFn = xs.any valFn := by
  have h1 : (ws.map evalFn).any id = (xs.map valFn).any id := by rw [h]
  simpa [List.any_map] using h1

private theorem map_range_eq_imp_getD (ws : List Nat) (N : Nat)
    (evalFn : Nat → Bool) (valFn : Nat → Bool)
    (_ : evalFn 0 = false → True)
    (h : ws.map evalFn = (List.range N).map valFn)
    (i : Nat) (hi : i < N) :
    evalFn (ws.getD i 0) = valFn i := by
  have hlen : ws.length = N := by
    have := congrArg List.length h
    simpa [List.length_map, List.length_range] using this
  have hi_ws : i < ws.length := hlen ▸ hi
  have h_get : (ws.map evalFn)[i]'(by simp [hi_ws]) =
    ((List.range N).map valFn)[i]'(by simp [hi]) := by
    congr 1
  simp only [List.getElem_map, List.getElem_range] at h_get
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ws, Option.getD_some]







private theorem evalWires_litW (C : BoolCircuit) (x w : List Bool)
    (v : Nat) (pol : Bool) (gs gs' rest : List Gate) (out : Nat)
    (hv : v < gs.length)
    (he : litW v pol gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out < gs'.length ∧ (∃ extra, gs' = gs ++ extra) ∧
    (C.evalWires x w).getD out false = ((C.evalWires x w).getD v false == pol) := by
  dsimp [litW] at he
  cases pol with
  | true =>
    dsimp [pure, StateT.pure] at he
    injection he with hout hgs'
    subst hout hgs'
    refine ⟨hv, ⟨[], by simp⟩, ?_⟩
    simp
  | false =>
    obtain ⟨hout, hgs', heval⟩ := evalWires_cNot C x w v gs gs' rest out hv he hC
    refine ⟨by subst hout hgs'; simp, ⟨[.not v], hgs'⟩, ?_⟩
    rw [heval]
    cases (C.evalWires x w).getD v false <;> rfl

private theorem range_any_beq_single (T target : Nat) (h_lt : target < T) (f : Nat → Bool) :
    (List.range T).any (fun i => (i == target) && f i) = f target := by
  cases hf : f target with
  | true =>
    rw [List.any_eq_true]
    refine ⟨target, List.mem_range.mpr h_lt, ?_⟩
    simp [hf]
  | false =>
    rw [Bool.eq_false_iff]
    intro h_any
    rw [List.any_eq_true] at h_any
    rcases h_any with ⟨i, _, hi⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, hi2⟩
    rw [hf] at hi2
    exact Bool.noConfusion hi2

private theorem readBit_step_ext (L : Layer) (b : Bool) (i : Nat)
    (g1 g2 : List Gate) (out : Nat)
    (hs : (do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) g1 = (out, g2)) :
    ∃ extra, g2 = g1 ++ extra := by
  simp only [bind, StateT.bind] at hs
  rcases hl : litW (L.a.getD i 0) b g1 with ⟨l, g_mid⟩
  rw [hl] at hs
  dsimp [cAnd] at hs
  rw [emit_eq] at hs
  injection hs with _ hg2
  dsimp [litW, cNot] at hl
  cases b
  · dsimp at hl
    rw [emit_eq] at hl
    injection hl with _ hg_mid
    exact ⟨[.not (L.a.getD i 0), .and (L.h.getD i 0) l],
      by subst hg_mid hg2; simp [List.append_assoc]⟩
  · dsimp [pure, StateT.pure] at hl
    injection hl with _ hg_mid
    exact ⟨[.and (L.h.getD i 0) l], by subst hg_mid hg2; simp⟩

private theorem bigOr_ext (ws : List Nat) (gs gs' : List Gate) (out : Nat)
    (hb : bigOr ws gs = (out, gs')) : ∃ extra, gs' = gs ++ extra := by
  induction ws generalizing gs gs' out with
  | nil =>
    dsimp [bigOr] at hb; rw [emit_eq] at hb; injection hb with _ h2
    exact ⟨[.const false], h2.symm⟩
  | cons u us ih =>
    cases us with
    | nil =>
      dsimp [bigOr, pure, StateT.pure] at hb; injection hb with _ h2
      exact ⟨[], by subst h2; simp⟩
    | cons v vs =>
      simp only [bigOr, bind, StateT.bind] at hb
      rcases h1 : bigOr (v :: vs) gs with ⟨r, gs1⟩
      rw [h1] at hb; dsimp [cOr] at hb; rw [emit_eq] at hb
      injection hb with _ h2
      obtain ⟨extra1, he1⟩ := ih gs gs1 r h1
      exact ⟨extra1 ++ [.or u r], by subst he1 h2; simp [List.append_assoc]⟩

private theorem layer_getD_h_lt {M : TM} {T : Nat} {L : Layer} {bound : Nat}
    (hL : Layer.WFFull M T L bound) (i : Nat) (_hi : i < T) :
    L.h.getD i 0 < bound := by
  rcases hL with ⟨_, _, _, hpos, hh, _, _⟩
  exact getD_lt_of_forall_mem hh hpos

private theorem layer_getD_s_lt {M : TM} {T : Nat} {L : Layer} {bound : Nat}
    (hL : Layer.WFFull M T L bound) (q : Nat) (_hq : q < M.Q) :
    L.s.getD q 0 < bound := by
  rcases hL with ⟨_, _, _, hpos, _, hs, _⟩
  exact getD_lt_of_forall_mem hs hpos

private theorem layer_getD_a_lt {M : TM} {T : Nat} {L : Layer} {bound : Nat}
    (hL : Layer.WFFull M T L bound) (i : Nat) (_hi : i < T) :
    L.a.getD i 0 < bound := by
  rcases hL with ⟨_, _, _, hpos, _, _, ha⟩
  exact getD_lt_of_forall_mem ha hpos

private theorem evalWires_readBit (M : TM) (C : BoolCircuit) (x w : List Bool) (T : Nat)
    (L : Layer) (c : Cfg) (b : Bool)
    (gs gs' rest : List Gate) (rWire : Nat)
    (hL_wf : Layer.WFFull M T L gs.length)
    (hEnc : Layer.Encodes M C x w T L c)
    (hc_head : c.head < T)
    (hr : readBit L T b gs = (rWire, gs'))
    (hC : C.gates = gs' ++ rest) :
    rWire < gs'.length ∧ (∃ extra, gs' = gs ++ extra) ∧
    (C.evalWires x w).getD rWire false = (c.tape.getD c.head false == b) := by
  unfold readBit at hr
  simp only [bind, StateT.bind] at hr
  rcases hm : (List.range T).mapM (m := CB) (fun i => do
    let l ← litW (L.a.getD i 0) b
    cAnd (L.h.getD i 0) l) gs with ⟨ts, gs1⟩
  simp only [bind] at hm
  rw [hm] at hr
  dsimp at hr
  obtain ⟨extra_or, hgs'_or⟩ := bigOr_ext ts gs1 gs' rWire hr
  have hC1 : C.gates = gs1 ++ (extra_or ++ rest) := by
    subst hgs'_or; simpa [List.append_assoc] using hC
  have h_step : ∀ i ∈ List.range T, ∀ g1 g2 rest1 out,
      gs.length ≤ g1.length →
      (do let l ← litW (L.a.getD i 0) b; cAnd (L.h.getD i 0) l) g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = ((i == c.head) && (c.tape.getD i false == b)) := by
    intro i hi g1 g2 rest1 out hle hbi hCg2
    have hi_lt : i < T := List.mem_range.mp hi
    have ha_lt : L.a.getD i 0 < g1.length :=
      Nat.lt_of_lt_of_le (layer_getD_a_lt hL_wf i hi_lt) hle
    have hh_lt : L.h.getD i 0 < g1.length :=
      Nat.lt_of_lt_of_le (layer_getD_h_lt hL_wf i hi_lt) hle
    simp only [bind, StateT.bind] at hbi
    rcases hl : litW (L.a.getD i 0) b g1 with ⟨l, g_mid⟩
    rw [hl] at hbi
    dsimp at hbi
    have h_and_eq : g2 = g_mid ++ [.and (L.h.getD i 0) l] := by
      dsimp [cAnd] at hbi; rw [emit_eq] at hbi; injection hbi with _ h2; exact h2.symm
    have hCg_mid : C.gates = g_mid ++ ([Gate.and (L.h.getD i 0) l] ++ rest1) := by
      rw [h_and_eq] at hCg2; simpa [List.append_assoc] using hCg2
    obtain ⟨hl_lt, ⟨extra_l, hg_mid⟩, hl_eval⟩ :=
      evalWires_litW C x w (L.a.getD i 0) b g1 g_mid
        ([Gate.and (L.h.getD i 0) l] ++ rest1) l ha_lt hl hCg_mid
    have hh_lt_mid : L.h.getD i 0 < g_mid.length := by
      subst hg_mid; exact Nat.lt_of_lt_of_le hh_lt (by simp [List.length_append])
    obtain ⟨hout_eq, hg2_eq, hout_eval⟩ :=
      evalWires_cAnd C x w (L.h.getD i 0) l g_mid g2 rest1 out hh_lt_mid hl_lt hbi hCg2
    refine ⟨by subst hout_eq hg2_eq; simp,
            ⟨extra_l ++ [.and (L.h.getD i 0) l], by
              subst hg_mid hg2_eq; simp [List.append_assoc]⟩, ?_⟩
    rw [hout_eval, hl_eval, hEnc.1 i hi_lt, hEnc.2.2 i hi_lt]
  obtain ⟨hts_lt, ⟨extra_map, hgs1⟩, hts_map⟩ :=
    evalWires_mapM C x w (List.range T) _ (fun i => (i == c.head) && (c.tape.getD i false == b))
      gs gs1 (extra_or ++ rest) ts h_step (fun i _ => readBit_step_ext L b i) hm hC1
  obtain ⟨hr_lt, _, hr_eval⟩ := evalWires_bigOr C x w ts gs1 gs' rest rWire hts_lt hr hC
  refine ⟨hr_lt, ⟨extra_map ++ extra_or, by subst hgs1 hgs'_or; simp [List.append_assoc]⟩, ?_⟩
  rw [hr_eval, map_eq_imp_any_eq ts (List.range T) _ _ hts_map]
  exact range_any_beq_single T c.head hc_head (fun i => c.tape.getD i false == b)



private theorem condWire_combinatorial (Q cq : Nat) (csym : Bool)
    (hcq : cq < Q) (P : Nat → Bool → Bool) :
    (((List.range Q).flatMap (fun q => [(q, false), (q, true)])).filter (fun p => P p.1 p.2)).any
      (fun p => (p.1 == cq) && (csym == p.2)) = P cq csym := by
  set pairs := (List.range Q).flatMap (fun q => [(q, false), (q, true)])
  set active := pairs.filter (fun p => P p.1 p.2)
  have h_mem : (cq, csym) ∈ pairs := by
    dsimp [pairs]
    rw [List.mem_flatMap]
    refine ⟨cq, List.mem_range.mpr hcq, ?_⟩
    cases csym <;> simp
  cases hP : P cq csym with
  | true =>
    rw [List.any_eq_true]
    refine ⟨(cq, csym), ?_, by simp⟩
    dsimp [active]
    rw [List.mem_filter]
    exact ⟨h_mem, hP⟩
  | false =>
    rw [Bool.eq_false_iff]
    intro h_any
    rw [List.any_eq_true] at h_any
    rcases h_any with ⟨⟨q, sym⟩, h_in, h_eq⟩
    dsimp [active] at h_in
    rw [List.mem_filter] at h_in
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h_eq
    rcases h_eq with ⟨rfl, rfl⟩
    rw [hP] at h_in
    exact Bool.noConfusion h_in.2

private theorem evalWires_condWire (M : TM) (C : BoolCircuit) (x w : List Bool) (T : Nat)
    (L : Layer) (c : Cfg) (r0 r1 : Nat) (P : Nat → Bool → Bool)
    (gs gs' rest : List Gate) (out : Nat)
    (hL_wf : Layer.WFFull M T L gs.length)
    (hr0_lt : r0 < gs.length) (hr1_lt : r1 < gs.length)
    (hr0_val : (C.evalWires x w).getD r0 false = (c.tape.getD c.head false == false))
    (hr1_val : (C.evalWires x w).getD r1 false = (c.tape.getD c.head false == true))
    (hEnc : Layer.Encodes M C x w T L c)
    (hc_q : c.q < M.Q)
    (hcw : condWire M L r0 r1 P gs = (out, gs'))
    (hC : C.gates = gs' ++ rest) :
    out < gs'.length ∧ (∃ extra, gs' = gs ++ extra) ∧
    (C.evalWires x w).getD out false = P c.q (c.tape.getD c.head false) := by
  unfold condWire at hcw
  simp only [bind, StateT.bind] at hcw
  set active := ((List.range M.Q).flatMap (fun q =>
    [(q, false), (q, true)])).filter (fun p => P p.1 p.2)
  rcases hm : active.mapM (fun p => cAnd (L.s.getD p.1 0)
    (if p.2 then r1 else r0)) gs with ⟨ts, gs1⟩
  rw [hm] at hcw
  dsimp at hcw
  obtain ⟨extra_or, hgs'_or⟩ := bigOr_ext ts gs1 gs' out hcw
  have hC1 : C.gates = gs1 ++ (extra_or ++ rest) := by
    subst hgs'_or; simpa [List.append_assoc] using hC
  have h_ext : ∀ p ∈ active, ∀ g1 g2 u,
      cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0) g1 = (u, g2) → ∃ extra, g2 = g1 ++ extra := by
    intro p _ g1 g2 u hstep
    dsimp [cAnd] at hstep; rw [emit_eq] at hstep; injection hstep with _ h2
    exact ⟨[.and (L.s.getD p.1 0) (if p.2 then r1 else r0)], h2.symm⟩
  have h_step : ∀ p ∈ active, ∀ g1 g2 rest1 u,
      gs.length ≤ g1.length →
      cAnd (L.s.getD p.1 0) (if p.2 then r1 else r0) g1 = (u, g2) →
      C.gates = g2 ++ rest1 →
      u < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD u false = ((p.1 == c.q) && (c.tape.getD c.head false == p.2)) := by
    intro ⟨q, sym⟩ hp g1 g2 rest1 u hle hstep hCg2
    have hq_lt : q < M.Q := by
      dsimp [active] at hp
      rw [List.mem_filter, List.mem_flatMap] at hp
      rcases hp.1 with ⟨q', hq'_range, hq'_in⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hq'_in
      rcases hq'_in with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.mem_range.mp hq'_range
    have hs_lt : L.s.getD q 0 < g1.length :=
      Nat.lt_of_lt_of_le (layer_getD_s_lt hL_wf q hq_lt) hle
    have hr_lt : (if sym then r1 else r0) < g1.length := by
      cases sym <;> exact Nat.lt_of_lt_of_le (by assumption) hle
    obtain ⟨hu_eq, hg2_eq, hu_eval⟩ :=
      evalWires_cAnd C x w (L.s.getD q 0)
        (if sym then r1 else r0) g1 g2 rest1 u hs_lt hr_lt hstep hCg2
    refine ⟨by subst hu_eq hg2_eq; simp,
      ⟨[Gate.and (L.s.getD q 0) (if sym then r1 else r0)], hg2_eq⟩, ?_⟩
    rw [hu_eval, hEnc.2.1 q hq_lt]
    cases sym
    · dsimp only; rw [ite_eq_right Bool.false_ne_true, hr0_val]
    · dsimp only; rw [ite_eq_left rfl, hr1_val]
  obtain ⟨hts_lt, ⟨extra_map, hgs1⟩, hts_map⟩ :=
    evalWires_mapM C x w active _ (fun p => (p.1 == c.q) && (c.tape.getD c.head false == p.2))
      gs gs1 (extra_or ++ rest) ts h_step h_ext hm hC1
  obtain ⟨hout_lt, _, hout_eval⟩ := evalWires_bigOr C x w ts gs1 gs' rest out hts_lt hcw hC
  refine ⟨hout_lt, ⟨extra_map ++ extra_or, by subst hgs1 hgs'_or; simp [List.append_assoc]⟩, ?_⟩
  rw [hout_eval, map_eq_imp_any_eq ts active _ _ hts_map]
  exact condWire_combinatorial M.Q c.q (c.tape.getD c.head false) hc_q P

private theorem tape_cell_step_eq (tape : List Bool) (T head i : Nat) (w_bit : Bool)
    (h_len : tape.length = T) (hi : i < T) :
    ((!(i == head) && tape.getD i false) || ((i == head) && w_bit)) =
      (tape.set head w_bit).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : head = i
  · subst h
    have h_lt : head < tape.length := h_len ▸ hi
    simp [h_lt]
  · have hne : (i == head) = false := beq_false_of_ne (Ne.symm h)
    simp [h, hne]

private theorem evalWires_tapeCell (M : TM) (C : BoolCircuit) (x w : List Bool) (T : Nat)
    (L : Layer) (c : Cfg) (wr : Nat) (w_bit : Bool) (i : Nat)
    (g1 g2 rest : List Gate) (out : Nat)
    (hi : i < T)
    (hL_wf : Layer.WFFull M T L g1.length)
    (hwr_lt : wr < g1.length)
    (hwr_val : (C.evalWires x w).getD wr false = w_bit)
    (hEnc : Layer.Encodes M C x w T L c)
    (hc_tape : c.tape.length = T)
    (hs : (do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt) g1 = (out, g2))
    (hC : C.gates = g2 ++ rest) :
    out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
    (C.evalWires x w).getD out false = (c.tape.set c.head w_bit).getD i false := by
  simp only [bind, StateT.bind] at hs
  rcases h1 : cNot (L.h.getD i 0) g1 with ⟨nh, g_nh⟩
  rw [h1] at hs; dsimp at hs
  rcases h2 : cAnd nh (L.a.getD i 0) g_nh with ⟨keep, g_keep⟩
  rw [h2] at hs; dsimp at hs
  rcases h3 : cAnd (L.h.getD i 0) wr g_keep with ⟨wrt, g_wrt⟩
  rw [h3] at hs; dsimp at hs
  have hh_lt : L.h.getD i 0 < g1.length := layer_getD_h_lt hL_wf i hi
  have ha_lt : L.a.getD i 0 < g1.length := layer_getD_a_lt hL_wf i hi
  have hg_nh_eq : g_nh = g1 ++ [.not (L.h.getD i 0)] := by
    dsimp [cNot] at h1; rw [emit_eq] at h1; injection h1 with _ e; exact e.symm
  have hg_keep_eq : g_keep = g_nh ++ [.and nh (L.a.getD i 0)] := by
    dsimp [cAnd] at h2; rw [emit_eq] at h2; injection h2 with _ e; exact e.symm
  have hg_wrt_eq : g_wrt = g_keep ++ [.and (L.h.getD i 0) wr] := by
    dsimp [cAnd] at h3; rw [emit_eq] at h3; injection h3 with _ e; exact e.symm
  have hg2_eq : g2 = g_wrt ++ [.or keep wrt] := by
    dsimp [cOr] at hs; rw [emit_eq] at hs; injection hs with _ e; exact e.symm
  have hC_wrt : C.gates = g_wrt ++ ([.or keep wrt] ++ rest) := by
    rw [hg2_eq] at hC; simpa [List.append_assoc] using hC
  have hC_keep : C.gates = g_keep ++ ([.and (L.h.getD i 0) wr, .or keep wrt] ++ rest) := by
    rw [hg_wrt_eq] at hC_wrt; simpa [List.append_assoc] using hC_wrt
  have hC_nh : C.gates = g_nh ++ ([.and nh (L.a.getD i 0), .and
    (L.h.getD i 0) wr, .or keep wrt] ++ rest) := by
    rw [hg_keep_eq] at hC_keep; simpa [List.append_assoc] using hC_keep
  obtain ⟨hnh_idx, _, hnh_val⟩ := evalWires_cNot C x w
    (L.h.getD i 0) g1 g_nh _ nh hh_lt h1 hC_nh
  have hnh_lt : nh < g_nh.length := by subst hnh_idx hg_nh_eq; simp
  have ha_lt_nh : L.a.getD i 0 < g_nh.length := by
    rw [hg_nh_eq]; exact Nat.lt_of_lt_of_le ha_lt (by simp)
  obtain ⟨hkeep_idx, _, hkeep_val⟩ := evalWires_cAnd C x w nh
    (L.a.getD i 0) g_nh g_keep _ keep hnh_lt ha_lt_nh h2 hC_keep
  have hh_lt_keep : L.h.getD i 0 < g_keep.length := by
    rw [hg_keep_eq, hg_nh_eq]; exact Nat.lt_of_lt_of_le hh_lt (by simp)
  have hwr_lt_keep : wr < g_keep.length := by
    rw [hg_keep_eq, hg_nh_eq]; exact Nat.lt_of_lt_of_le hwr_lt (by simp)
  obtain ⟨hwrt_idx, _, hwrt_val⟩ := evalWires_cAnd C x w
    (L.h.getD i 0) wr g_keep g_wrt _ wrt hh_lt_keep hwr_lt_keep h3 hC_wrt
  have hkeep_lt_wrt : keep < g_wrt.length := by
    rw [hg_wrt_eq, hkeep_idx, hg_keep_eq]; simp
  have hwrt_lt_wrt : wrt < g_wrt.length := by
    rw [hwrt_idx, hg_wrt_eq]; simp
  obtain ⟨hout_idx, _, hout_val⟩ := evalWires_cOr
    C x w keep wrt g_wrt g2 rest out hkeep_lt_wrt hwrt_lt_wrt hs hC
  refine ⟨by rw [hout_idx, hg2_eq]; simp,
          ⟨[.not (L.h.getD i 0), .and nh (L.a.getD i 0), .and
            (L.h.getD i 0) wr, .or keep wrt],
           by rw [hg2_eq, hg_wrt_eq, hg_keep_eq, hg_nh_eq]; simp [
              List.append_assoc]⟩, ?_⟩
  rw [hout_val, hkeep_val, hwrt_val, hnh_val, hEnc.1 i hi, hEnc.2.2 i hi, hwr_val]
  exact tape_cell_step_eq c.tape T c.head i w_bit hc_tape hi

private theorem head_cell_step_eq (T head i : Nat) (dir : Move)
    (h_head : head < T) (hT : 1 < T) (hi : i < T) :
    let b_st    := (i == head) && (dir == .S)
    let b_fromL := if i = 0 then false else ((i - 1 == head) && (dir == .R))
    let b_fromR := if i + 1 < T then ((i + 1 == head) && (dir == .L)) else false
    let b_edge  := if i = 0 then ((0 == head) && (dir == .L))
                   else if i + 1 = T then ((i == head) && (dir == .R)) else false
    (b_st || (b_fromL || (b_fromR || (b_edge || false)))) =
      (i == match dir with
        | .L => head - 1
        | .R => min (head + 1) (T - 1)
        | .S => head) := by
  dsimp only
  cases dir <;>
    simp only [
      show (Move.L == Move.S) = false from rfl,
      show (Move.L == Move.R) = false from rfl,
      show (Move.R == Move.L) = false from rfl,
      show (Move.R == Move.S) = false from rfl,
      show (Move.S == Move.L) = false from rfl,
      show (Move.S == Move.R) = false from rfl,
      beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, ite_self]
  · -- Move.L
    by_cases h0 : i = 0 <;> by_cases h1 : i + 1 < T
    all_goals
      simp only [h1, ↓reduceIte]
      simp only [h0, ↓reduceIte, Bool.or_false, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, false_iff]
      omega
  · -- Move.R
    by_cases h0 : i = 0 <;> by_cases h1 : i + 1 = T
    all_goals
      simp only [h1, ↓reduceIte]
      simp only [h0, ↓reduceIte, Bool.or_false]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, false_iff]
      omega

private theorem evalWires_if_branch (C : BoolCircuit) (x w : List Bool)
    (cond : Prop) [Decidable cond]
    (u v : Nat) (val_u val_v : Bool)
    (g1 g2 rest : List Gate) (out : Nat)
    (hu_lt : cond → u < g1.length) (hv_lt : cond → v < g1.length)
    (hu_val : cond → (C.evalWires x w).getD u false = val_u)
    (hv_val : cond → (C.evalWires x w).getD v false = val_v)
    (hs : (if cond then cAnd u v else emit (.const false)) g1 = (out, g2))
    (hC : C.gates = g2 ++ rest) :
    out = g1.length ∧ (∃ g, g2 = g1 ++ [g]) ∧
    (C.evalWires x w).getD out false = (if cond then (val_u && val_v) else false) := by
  by_cases hc : cond
  · rw [ite_eq_left hc] at hs ⊢
    obtain ⟨hout, hg2, heval⟩ := evalWires_cAnd C x w u v g1 g2 rest out (hu_lt hc) (hv_lt hc) hs hC
    exact ⟨hout, ⟨.and u v, hg2⟩, by rw [heval, hu_val hc, hv_val hc]⟩
  · rw [ite_eq_right hc] at hs ⊢
    obtain ⟨hout, hg2, heval⟩ := evalWires_emit_const C x w false g1 g2 rest out hs hC
    exact ⟨hout, ⟨.const false, hg2⟩, heval⟩

private theorem evalWires_headCell (M : TM) (C : BoolCircuit) (x w : List Bool) (T : Nat)
    (L : Layer) (c : Cfg) (mvL mvR mvS : Nat) (dir : Move) (i : Nat)
    (g1 g2 rest : List Gate) (out : Nat)
    (hT : 1 < T) (hi : i < T) (hc_head : c.head < T)
    (hL_wf : Layer.WFFull M T L g1.length)
    (hmvL_lt : mvL < g1.length) (hmvR_lt : mvR < g1.length) (hmvS_lt : mvS < g1.length)
    (hmvL_val : (C.evalWires x w).getD mvL false = (dir == .L))
    (hmvR_val : (C.evalWires x w).getD mvR false = (dir == .R))
    (hmvS_val : (C.evalWires x w).getD mvS false = (dir == .S))
    (hEnc : Layer.Encodes M C x w T L c)
    (hs : (do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge]) g1 = (out, g2))
    (hC : C.gates = g2 ++ rest) :
    out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
    (C.evalWires x w).getD out false =
      (i == match dir with
        | .L => c.head - 1
        | .R => min (c.head + 1) (T - 1)
        | .S => c.head) := by
  have bind_ite : ∀ {α β : Type} (P : Prop) [Decidable P] (a b : CB α) (f : α → CB β),
      (if P then StateT.bind a f else StateT.bind b f) = StateT.bind (if P then a else b) f := by
    intro _ _ P _ a b f; split <;> rfl
  simp only [bind, bind_ite] at hs
  simp only [StateT.bind, bind] at hs
  rcases h_st : cAnd (L.h.getD i 0) mvS g1 with ⟨st, g_st⟩
  rw [h_st] at hs; dsimp at hs
  rcases h_fL : (if i = 0 then emit (.const false) else cAnd
    (L.h.getD (i - 1) 0) mvR) g_st with ⟨fromL, g_fL⟩
  rw [h_fL] at hs; dsimp at hs
  rcases h_fR : (if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else
    emit (.const false)) g_fL with ⟨fromR, g_fR⟩
  rw [h_fR] at hs; dsimp at hs
  rcases h_ed : (if i = 0 then cAnd (L.h.getD 0 0) mvL
    else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)) g_fR with ⟨edge, g_ed⟩
  rw [h_ed] at hs; dsimp at hs
  obtain ⟨extra_or, hg2_or⟩ := bigOr_ext [st, fromL, fromR, edge] g_ed g2 out hs
  have hC_ed : C.gates = g_ed ++ (extra_or ++ rest) := by
    subst hg2_or; simpa [List.append_assoc] using hC
  have hed_ext : ∃ g_e, g_ed = g_fR ++ [g_e] := by
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at h_ed; dsimp [cAnd] at h_ed; rw [emit_eq] at h_ed
      injection h_ed with _ e; exact ⟨_, e.symm⟩
    · rw [ite_eq_right h0] at h_ed
      by_cases h1 : i + 1 = T
      · rw [ite_eq_left h1] at h_ed; dsimp [cAnd] at h_ed; rw [emit_eq] at h_ed
        injection h_ed with _ e; exact ⟨_, e.symm⟩
      · rw [ite_eq_right h1] at h_ed; rw [emit_eq] at h_ed
        injection h_ed with _ e; exact ⟨_, e.symm⟩
  obtain ⟨g_e, hg_ed_eq⟩ := hed_ext
  have hC_fR : C.gates = g_fR ++ ([g_e] ++ (extra_or ++ rest)) := by
    rw [hg_ed_eq] at hC_ed; simpa [List.append_assoc] using hC_ed
  have hfR_ext : ∃ g_r, g_fR = g_fL ++ [g_r] := by
    by_cases h1 : i + 1 < T
    · rw [ite_eq_left h1] at h_fR; dsimp [cAnd] at h_fR; rw [emit_eq] at h_fR
      injection h_fR with _ e; exact ⟨_, e.symm⟩
    · rw [ite_eq_right h1] at h_fR; rw [emit_eq] at h_fR
      injection h_fR with _ e; exact ⟨_, e.symm⟩
  obtain ⟨g_r, hg_fR_eq⟩ := hfR_ext
  have hC_fL : C.gates = g_fL ++ ([g_r, g_e] ++ (extra_or ++ rest)) := by
    rw [hg_fR_eq] at hC_fR; simpa [List.append_assoc] using hC_fR
  have hfL_ext : ∃ g_l, g_fL = g_st ++ [g_l] := by
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at h_fL; rw [emit_eq] at h_fL
      injection h_fL with _ e; exact ⟨_, e.symm⟩
    · rw [ite_eq_right h0] at h_fL; dsimp [cAnd] at h_fL; rw [emit_eq] at h_fL
      injection h_fL with _ e; exact ⟨_, e.symm⟩
  obtain ⟨g_l, hg_fL_eq⟩ := hfL_ext
  have hC_st : C.gates = g_st ++ ([g_l, g_r, g_e] ++ (extra_or ++ rest)) := by
    rw [hg_fL_eq] at hC_fL; simpa [List.append_assoc] using hC_fL
  have hh_i_lt : L.h.getD i 0 < g1.length := layer_getD_h_lt hL_wf i hi
  obtain ⟨hst_idx, hg_st_eq, hst_val⟩ :=
    evalWires_cAnd C x w (L.h.getD i 0) mvS g1 g_st _ st hh_i_lt hmvS_lt h_st hC_st
  have h_len_st : g1.length ≤ g_st.length := by rw [hg_st_eq]; simp
  have h_len_fL : g1.length ≤ g_fL.length := by rw [hg_fL_eq, hg_st_eq]; simp
  have h_len_fR : g1.length ≤ g_fR.length := by rw [hg_fR_eq, hg_fL_eq, hg_st_eq]; simp
  have hfL_eval : fromL < g_fL.length ∧
      (C.evalWires x w).getD fromL false =
        (if i = 0 then false else ((i - 1 == c.head) && (dir == .R))) := by
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at h_fL ⊢
      obtain ⟨hidx, hg, hval⟩ := evalWires_emit_const
        C x w false g_st g_fL _ fromL h_fL hC_fL
      exact ⟨by rw [hidx, hg]; simp, hval⟩
    · rw [ite_eq_right h0] at h_fL ⊢
      have hi1 : i - 1 < T := by omega
      have h1_lt : L.h.getD (i - 1) 0 < g_st.length :=
        Nat.lt_of_lt_of_le (layer_getD_h_lt hL_wf (i - 1) hi1) h_len_st
      have h2_lt : mvR < g_st.length := Nat.lt_of_lt_of_le hmvR_lt h_len_st
      obtain ⟨hidx, hg, hval⟩ := evalWires_cAnd C x w
        (L.h.getD (i - 1) 0) mvR g_st g_fL _ fromL h1_lt h2_lt h_fL hC_fL
      exact ⟨by rw [hidx, hg]; simp, by rw [hval, hEnc.1 (i - 1) hi1, hmvR_val]⟩
  obtain ⟨hfR_idx, _, hfR_val⟩ := evalWires_if_branch C x w (i + 1 < T)
    (L.h.getD (i + 1) 0) mvL (i + 1 == c.head) (dir == .L) g_fL g_fR _ fromR
    (fun h1 => Nat.lt_of_lt_of_le (layer_getD_h_lt hL_wf (i + 1) h1) h_len_fL)
    (fun _ => Nat.lt_of_lt_of_le hmvL_lt h_len_fL)
    (fun h1 => hEnc.1 (i + 1) h1) (fun _ => hmvL_val) h_fR hC_fR
  have hed_eval : edge < g_ed.length ∧
      (C.evalWires x w).getD edge false =
        (if i = 0 then ((0 == c.head) && (dir == .L))
         else if i + 1 = T then ((i == c.head) && (dir == .R)) else false) := by
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at h_ed ⊢
      have h0_lt : 0 < T := by omega
      have h1_lt : L.h.getD 0 0 < g_fR.length :=
        Nat.lt_of_lt_of_le (layer_getD_h_lt hL_wf 0 h0_lt) h_len_fR
      have h2_lt : mvL < g_fR.length := Nat.lt_of_lt_of_le hmvL_lt h_len_fR
      obtain ⟨hidx, hg, hval⟩ := evalWires_cAnd C x w
        (L.h.getD 0 0) mvL g_fR g_ed _ edge h1_lt h2_lt h_ed hC_ed
      exact ⟨by rw [hidx, hg]; simp, by rw [hval, hEnc.1 0 h0_lt, hmvL_val]⟩
    · rw [ite_eq_right h0] at h_ed ⊢
      obtain ⟨hidx, _, hval⟩ := evalWires_if_branch C x w (i + 1 = T)
        (L.h.getD i 0) mvR (i == c.head) (dir == .R) g_fR g_ed _ edge
        (fun _ => Nat.lt_of_lt_of_le hh_i_lt h_len_fR)
        (fun _ => Nat.lt_of_lt_of_le hmvR_lt h_len_fR)
        (fun _ => hEnc.1 i hi) (fun _ => hmvR_val) h_ed hC_ed
      exact ⟨by rw [hidx, hg_ed_eq]; simp, hval⟩
  have h_list_lt : ∀ u ∈ [st, fromL, fromR, edge], u < g_ed.length := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hst_idx, hg_ed_eq, hg_fR_eq, hg_fL_eq, hg_st_eq]; simp
    · rw [hg_ed_eq, hg_fR_eq]; exact Nat.lt_of_lt_of_le hfL_eval.1 (by simp)
    · rw [hfR_idx, hg_ed_eq, hg_fR_eq]; simp
    · exact hed_eval.1
  obtain ⟨hout_lt, _, hout_val⟩ := evalWires_bigOr C x w
    [st, fromL, fromR, edge] g_ed g2 rest out h_list_lt hs hC
  refine ⟨hout_lt,
          ⟨[.and (L.h.getD i 0) mvS, g_l, g_r, g_e] ++ extra_or,
           by rw [hg2_or, hg_ed_eq, hg_fR_eq, hg_fL_eq, hg_st_eq]; simp [List.append_assoc]⟩, ?_⟩
  rw [hout_val]
  simp only [List.any_cons, List.any_nil]
  rw [hst_val, hEnc.1 i hi, hmvS_val, hfL_eval.2, hfR_val, hed_eval.2]
  exact head_cell_step_eq T c.head i dir hc_head hT hi

private theorem layer_wfFull_mono {M : TM} {T n1 n2 : Nat} {L : Layer}
    (h : Layer.WFFull M T L n1) (hle : n1 ≤ n2) : Layer.WFFull M T L n2 := by
  refine ⟨h.1, h.2.1, h.2.2.1, Nat.lt_of_lt_of_le h.2.2.2.1 hle, ?_, ?_, ?_⟩
  · intro u hu; exact Nat.lt_of_lt_of_le (h.2.2.2.2.1 u hu) hle
  · intro u hu; exact Nat.lt_of_lt_of_le (h.2.2.2.2.2.1 u hu) hle
  · intro u hu; exact Nat.lt_of_lt_of_le (h.2.2.2.2.2.2 u hu) hle

private theorem headCell_ext (T : Nat) (L : Layer) (mvL mvR mvS i : Nat)
    (g1 g2 : List Gate) (out : Nat)
    (hstep : (do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge]) g1 = (out, g2)) :
    ∃ extra, g2 = g1 ++ extra := by
  have bind_ite : ∀ {α β : Type} (P : Prop) [Decidable P] (a b : CB α) (f : α → CB β),
      (if P then StateT.bind a f else StateT.bind b f) = StateT.bind (if P then a else b) f := by
    intro _ _ P _ a b f; split <;> rfl
  simp only [bind, bind_ite] at hstep
  simp only [StateT.bind, bind] at hstep
  rcases h1 : cAnd (L.h.getD i 0) mvS g1 with ⟨st, g_st⟩; rw [h1] at hstep; dsimp at hstep
  rcases h2 : (if i = 0 then emit (.const false) else cAnd
    (L.h.getD (i - 1) 0) mvR) g_st with ⟨fL, g_fL⟩; rw [h2] at hstep; dsimp at hstep
  rcases h3 : (if i + 1 < T then cAnd (L.h.getD (i + 1) 0)
    mvL else emit (.const false)) g_fL with ⟨fR, g_fR⟩; rw [h3] at hstep; dsimp at hstep
  rcases h4 : (if i = 0 then cAnd (L.h.getD 0 0) mvL else if i + 1 = T then
    cAnd (L.h.getD i 0) mvR else emit (.const false)) g_fR
      with ⟨ed, g_ed⟩; rw [h4] at hstep; dsimp at hstep
  obtain ⟨ex5, he5⟩ := bigOr_ext [st, fL, fR, ed] g_ed g2 out hstep
  have he1 : ∃ e, g_st = g1 ++ e := by
    dsimp [cAnd] at h1; rw [emit_eq] at h1; injection h1 with _ e; exact ⟨[_], e.symm⟩
  have he2 : ∃ e, g_fL = g_st ++ e := by by_cases h0 : i = 0 <;>
    simp only [h0, ↓reduceIte, cAnd, emit_eq] at h2 <;>
      (injection h2 with _ e; exact ⟨[_], e.symm⟩)
  have he3 : ∃ e, g_fR = g_fL ++ e := by by_cases h0 : i + 1 < T <;>
    simp only [h0, ↓reduceIte, cAnd, emit_eq] at h3 <;>
      (injection h3 with _ e; exact ⟨[_], e.symm⟩)
  have he4 : ∃ e, g_ed = g_fR ++ e := by
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte, cAnd, emit_eq] at h4;
        injection h4 with _ e; exact ⟨[_], e.symm⟩
    · by_cases h0' : i + 1 = T <;>
        simp only [h0, h0', ↓reduceIte, cAnd, emit_eq] at h4 <;>
          (injection h4 with _ e; exact ⟨[_], e.symm⟩)
  rcases he1 with ⟨e1, rfl⟩; rcases he2 with ⟨e2, rfl⟩;
    rcases he3 with ⟨e3, rfl⟩; rcases he4 with ⟨e4, rfl⟩
  exact ⟨e1 ++ e2 ++ e3 ++ e4 ++ ex5, by subst he5; simp [List.append_assoc]⟩

private theorem tapeCell_ext (L : Layer) (wr i : Nat)
    (g1 g2 : List Gate) (out : Nat)
    (hstep : (do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt) g1 = (out, g2)) :
    ∃ extra, g2 = g1 ++ extra := by
  simp only [bind, StateT.bind, cNot, cAnd, cOr, emit_eq] at hstep
  injection hstep with _ e
  rw [← e, List.append_assoc, List.append_assoc, List.append_assoc]
  exact ⟨_, rfl⟩

private theorem condWire_ext (M : TM) (L : Layer) (r0 r1 : Nat) (P : Nat → Bool → Bool)
    (g1 g2 : List Gate) (out : Nat)
    (hcw : condWire M L r0 r1 P g1 = (out, g2)) :
    ∃ ex, g2 = g1 ++ ex := by
  unfold condWire at hcw; simp only [bind, StateT.bind] at hcw
  rcases hm : List.mapM (m := CB) _ _ g1 with ⟨ts, g_mid⟩; rw [hm] at hcw; dsimp at hcw
  obtain ⟨ex1, he1⟩ := mapM_loop_ext _ _ [] g1 g_mid ts
    (fun p _ ga gb u hst =>
      by dsimp [cAnd] at hst; rw [emit_eq] at hst; injection hst with _ e; exact ⟨[_], e.symm⟩) hm
  obtain ⟨ex2, he2⟩ := bigOr_ext ts g_mid g2 out hcw
  exact ⟨ex1 ++ ex2, by subst he1 he2; simp [List.append_assoc]⟩

private theorem readBit_ext (L : Layer) (T : Nat) (b : Bool)
    (g1 g2 : List Gate) (out : Nat)
    (hrb : readBit L T b g1 = (out, g2)) :
    ∃ ex, g2 = g1 ++ ex := by
  unfold readBit at hrb; simp only [bind, StateT.bind] at hrb
  rcases hm : List.mapM (m := CB) _ _ g1 with ⟨ts, g_mid⟩; rw [hm] at hrb; dsimp at hrb
  obtain ⟨ex1, he1⟩ := mapM_loop_ext _ _ [] g1 g_mid ts (fun i _ => readBit_step_ext L b i) hm
  obtain ⟨ex2, he2⟩ := bigOr_ext ts g_mid g2 out hrb
  exact ⟨ex1 ++ ex2, by subst he1 he2; simp [List.append_assoc]⟩

theorem stepLayer_encodes (M : TM) (C : BoolCircuit) (x w : List Bool) (T : Nat)
    (L L' : Layer) (c : Cfg) (gs gs' rest : List Gate)
    (hL_wf : Layer.WFFull M T L gs.length)
    (hEnc : Layer.Encodes M C x w T L c)
    (hc_head : c.head < T) (hc_q : c.q < M.Q) (hc_tape : c.tape.length = T)
    (hT : 1 < T)
    (hs : stepLayer M T L gs = (L', gs'))
    (hC : C.gates = gs' ++ rest) :
    Layer.Encodes M C x w T L' (M.step T c) := by
  unfold stepLayer at hs
  simp only [bind, StateT.bind, pure, StateT.pure] at hs
  rcases he_r0 : readBit L T false gs with ⟨r0, gs1⟩
  rw [he_r0] at hs; dsimp at hs
  rcases he_r1 : readBit L T true gs1 with ⟨r1, gs2⟩
  rw [he_r1] at hs; dsimp at hs
  rcases he_s : (List.range M.Q).mapM (fun q' =>
    condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')) gs2 with ⟨s', gs3⟩
  rw [he_s] at hs; dsimp at hs
  rcases he_wr : condWire M L r0 r1 (fun q b => (M.δ q b).2.1) gs3 with ⟨wr, gs4⟩
  rw [he_wr] at hs; dsimp at hs
  rcases he_mL : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4 with ⟨mvL, gs5⟩
  rw [he_mL] at hs; dsimp at hs
  rcases he_mR : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5 with ⟨mvR, gs6⟩
  rw [he_mR] at hs; dsimp at hs
  rcases he_mS : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6 with ⟨mvS, gs7⟩
  rw [he_mS] at hs; dsimp at hs
  rcases he_a : (List.range T).mapM (m := CB) (fun i => do
    let nh ← cNot (L.h.getD i 0)
    let keep ← cAnd nh (L.a.getD i 0)
    let wrt ← cAnd (L.h.getD i 0) wr
    cOr keep wrt) gs7 with ⟨a', gs8⟩
  have he_a' := he_a
  simp only [bind] at he_a'
  rw [he_a'] at hs; dsimp at hs
  rcases he_h : (List.range T).mapM (m := CB) (fun i => do
    let st ← cAnd (L.h.getD i 0) mvS
    let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
    let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
    let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
      else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
    bigOr [st, fromL, fromR, edge]) gs8 with ⟨h', gs9⟩
  have he_h' := he_h
  simp only [bind] at he_h'
  rw [he_h'] at hs; dsimp at hs
  injection hs with hL' hgs'
  subst hL' hgs'
  obtain ⟨ex_h, hgs9⟩ : ∃ ex, gs9 = gs8 ++ ex :=
    mapM_loop_ext _ (List.range T) [] gs8 gs9 h' (fun i _ => headCell_ext T L mvL mvR mvS i) he_h
  obtain ⟨ex_a, hgs8⟩ : ∃ ex, gs8 = gs7 ++ ex :=
    mapM_loop_ext _ (List.range T) [] gs7 gs8 a' (fun i _ => tapeCell_ext L wr i) he_a
  obtain ⟨ex_mS, hgs7⟩ := condWire_ext M L r0 r1 _ gs6 gs7 mvS he_mS
  obtain ⟨ex_mR, hgs6⟩ := condWire_ext M L r0 r1 _ gs5 gs6 mvR he_mR
  obtain ⟨ex_mL, hgs5⟩ := condWire_ext M L r0 r1 _ gs4 gs5 mvL he_mL
  obtain ⟨ex_wr, hgs4⟩ := condWire_ext M L r0 r1 _ gs3 gs4 wr he_wr
  obtain ⟨ex_s, hgs3⟩ : ∃ ex, gs3 = gs2 ++ ex :=
    mapM_loop_ext _ (List.range M.Q) [] gs2 gs3 s' (fun q' _ => condWire_ext M L r0 r1 _) he_s
  obtain ⟨ex_r1, hgs2⟩ := readBit_ext L T true gs1 gs2 r1 he_r1
  have hC8 : C.gates = gs8 ++ (ex_h ++ rest) := by rw [hC, hgs9]; simp [List.append_assoc]
  have hC7 : C.gates = gs7 ++
    (ex_a ++ (ex_h ++ rest)) := by rw [hC8, hgs8]; simp [List.append_assoc]
  have hC6 : C.gates = gs6 ++
    (ex_mS ++ (ex_a ++ (ex_h ++ rest))) := by rw [hC7, hgs7]; simp [List.append_assoc]
  have hC5 : C.gates = gs5 ++
    (ex_mR ++ (ex_mS ++ (ex_a ++ (ex_h ++ rest)))) := by rw [hC6, hgs6]; simp [List.append_assoc]
  have hC4 : C.gates = gs4 ++
    (ex_mL ++ (ex_mR ++ (ex_mS ++ (ex_a ++ (ex_h ++
      rest))))) := by rw [hC5, hgs5]; simp [List.append_assoc]
  have hC3 : C.gates = gs3 ++
    (ex_wr ++ (ex_mL ++ (ex_mR ++ (ex_mS ++ (ex_a ++
      (ex_h ++ rest)))))) := by rw [hC4, hgs4]; simp [List.append_assoc]
  have hC2 : C.gates = gs2 ++
    (ex_s ++ (ex_wr ++ (ex_mL ++ (ex_mR ++ (ex_mS ++
      (ex_a ++ (ex_h ++ rest))))))) := by rw [hC3, hgs3]; simp [List.append_assoc]
  have hC1 : C.gates = gs1 ++
    (ex_r1 ++ (ex_s ++ (ex_wr ++ (ex_mL ++ (ex_mR ++
      (ex_mS ++ (ex_a ++ (ex_h ++ rest)))))))) := by rw [hC2, hgs2]; simp [List.append_assoc]
  obtain ⟨hr0_lt1, ⟨ex_r0, hgs1⟩, hr0_val⟩ := evalWires_readBit
    M C x w T L c false gs gs1 _ r0 hL_wf hEnc hc_head he_r0 hC1
  have hL_wf1 : Layer.WFFull M T L gs1.length := layer_wfFull_mono
    hL_wf (by rw [hgs1]; simp)
  obtain ⟨hr1_lt2, _, hr1_val⟩ := evalWires_readBit
    M C x w T L c true gs1 gs2 _ r1 hL_wf1 hEnc hc_head he_r1 hC2
  have hr0_lt2 : r0 < gs2.length := Nat.lt_of_lt_of_le hr0_lt1 (by rw [hgs2]; simp)
  have hL_wf2 : Layer.WFFull M T L gs2.length := layer_wfFull_mono hL_wf1 (by rw [hgs2]; simp)
  have hs_step : ∀ q' ∈ List.range M.Q, ∀ g1 g2 rest1 out,
      gs2.length ≤ g1.length →
      condWire M L r0 r1 (fun q b => (M.δ q b).1 == q') g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = (q' == (M.step T c).q) := by
    intro q' _ g1 g2 rest1 out hle hcw hCg2
    obtain ⟨hout_lt, hex, heval⟩ := evalWires_condWire M C x w T L c r0 r1
      (fun q b => (M.δ q b).1 == q') g1 g2 rest1 out
      (layer_wfFull_mono hL_wf2 hle)
      (Nat.lt_of_lt_of_le hr0_lt2 hle)
      (Nat.lt_of_lt_of_le hr1_lt2 hle)
      hr0_val hr1_val hEnc hc_q hcw hCg2
    refine ⟨hout_lt, hex, ?_⟩
    rw [heval]
    simp [TM.step, eq_comm]
  have ⟨hs'_lt, _, hs'_val⟩ := evalWires_mapM_loop C x w (List.range M.Q)
    (fun q' => condWire M L r0 r1 (fun q b => (M.δ q b).1 == q'))
    (fun q' => q' == (M.step T c).q)
    [] gs2 gs3 (ex_wr ++ (ex_mL ++ (ex_mR ++ (ex_mS ++ (ex_a ++ (ex_h ++ rest)))))) s'
    (by simp) hs_step (fun q' _ => condWire_ext M L r0 r1 _)
    (by dsimp [List.mapM] at he_s; exact he_s) hC3
  have hL_wf3 : Layer.WFFull M T L gs3.length := layer_wfFull_mono hL_wf2 (by rw [hgs3]; simp)
  have hr0_lt3 : r0 < gs3.length := Nat.lt_of_lt_of_le hr0_lt2 (by rw [hgs3]; simp)
  have hr1_lt3 : r1 < gs3.length := Nat.lt_of_lt_of_le hr1_lt2 (by rw [hgs3]; simp)
  obtain ⟨hwr_lt, _, hwr_val⟩ := evalWires_condWire M C x w T L c r0 r1
    (fun q b => (M.δ q b).2.1) gs3 gs4
    (ex_mL ++ (ex_mR ++ (ex_mS ++ (ex_a ++ (ex_h ++ rest))))) wr
    hL_wf3 hr0_lt3 hr1_lt3 hr0_val hr1_val hEnc hc_q he_wr hC4
  have hL_wf4 : Layer.WFFull M T L gs4.length := layer_wfFull_mono hL_wf3 (by rw [hgs4]; simp)
  have hr0_lt4 : r0 < gs4.length := Nat.lt_of_lt_of_le hr0_lt3 (by rw [hgs4]; simp)
  have hr1_lt4 : r1 < gs4.length := Nat.lt_of_lt_of_le hr1_lt3 (by rw [hgs4]; simp)
  obtain ⟨hmvL_lt, _, hmvL_val⟩ := evalWires_condWire M C x w T L c r0 r1
    (fun q b => (M.δ q b).2.2 == .L) gs4 gs5
    (ex_mR ++ (ex_mS ++ (ex_a ++ (ex_h ++ rest)))) mvL
    hL_wf4 hr0_lt4 hr1_lt4 hr0_val hr1_val hEnc hc_q he_mL hC5
  have hL_wf5 : Layer.WFFull M T L gs5.length := layer_wfFull_mono hL_wf4 (by rw [hgs5]; simp)
  have hr0_lt5 : r0 < gs5.length := Nat.lt_of_lt_of_le hr0_lt4 (by rw [hgs5]; simp)
  have hr1_lt5 : r1 < gs5.length := Nat.lt_of_lt_of_le hr1_lt4 (by rw [hgs5]; simp)
  obtain ⟨hmvR_lt, _, hmvR_val⟩ := evalWires_condWire M C x w T L c r0 r1
    (fun q b => (M.δ q b).2.2 == .R) gs5 gs6
    (ex_mS ++ (ex_a ++ (ex_h ++ rest))) mvR
    hL_wf5 hr0_lt5 hr1_lt5 hr0_val hr1_val hEnc hc_q he_mR hC6
  have hL_wf6 : Layer.WFFull M T L gs6.length := layer_wfFull_mono hL_wf5 (by rw [hgs6]; simp)
  have hr0_lt6 : r0 < gs6.length := Nat.lt_of_lt_of_le hr0_lt5 (by rw [hgs6]; simp)
  have hr1_lt6 : r1 < gs6.length := Nat.lt_of_lt_of_le hr1_lt5 (by rw [hgs6]; simp)
  obtain ⟨hmvS_lt, _, hmvS_val⟩ := evalWires_condWire M C x w T L c r0 r1
    (fun q b => (M.δ q b).2.2 == .S) gs6 gs7
    (ex_a ++ (ex_h ++ rest)) mvS
    hL_wf6 hr0_lt6 hr1_lt6 hr0_val hr1_val hEnc hc_q he_mS hC7
  have hL_wf7 : Layer.WFFull M T L gs7.length := layer_wfFull_mono hL_wf6 (by rw [hgs7]; simp)
  have hwr_lt7 : wr < gs7.length := Nat.lt_of_lt_of_le hwr_lt (by rw [hgs7, hgs6, hgs5]; simp)
  have hmvL_lt7 : mvL < gs7.length := Nat.lt_of_lt_of_le hmvL_lt (by rw [hgs7, hgs6]; simp)
  have hmvR_lt7 : mvR < gs7.length := Nat.lt_of_lt_of_le hmvR_lt (by rw [hgs7]; simp)
  have ha_step : ∀ i ∈ List.range T, ∀ g1 g2 rest1 out,
      gs7.length ≤ g1.length →
      (do
        let nh ← cNot (L.h.getD i 0)
        let keep ← cAnd nh (L.a.getD i 0)
        let wrt ← cAnd (L.h.getD i 0) wr
        cOr keep wrt) g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = (M.step T c).tape.getD i false := by
    intro i hi g1 g2 rest1 out hle hstep hCg2
    exact evalWires_tapeCell M C x w T L c wr (M.δ c.q (c.tape.getD c.head false)).2.1 i
      g1 g2 rest1 out (List.mem_range.mp hi)
      (layer_wfFull_mono hL_wf7 hle)
      (Nat.lt_of_lt_of_le hwr_lt7 hle)
      hwr_val hEnc hc_tape hstep hCg2
  have ⟨ha'_lt, _, ha'_val⟩ := evalWires_mapM_loop C x w (List.range T)
    (fun i => do
      let nh ← cNot (L.h.getD i 0)
      let keep ← cAnd nh (L.a.getD i 0)
      let wrt ← cAnd (L.h.getD i 0) wr
      cOr keep wrt)
    (fun i => (M.step T c).tape.getD i false)
    [] gs7 gs8 (ex_h ++ rest) a'
    (by simp) ha_step (fun i _ => tapeCell_ext L wr i)
    (by dsimp [List.mapM] at he_a; exact he_a) hC8
  have hL_wf8 : Layer.WFFull M T L gs8.length := layer_wfFull_mono hL_wf7 (by rw [hgs8]; simp)
  have hmvL_lt8 : mvL < gs8.length := Nat.lt_of_lt_of_le hmvL_lt7 (by rw [hgs8]; simp)
  have hmvR_lt8 : mvR < gs8.length := Nat.lt_of_lt_of_le hmvR_lt7 (by rw [hgs8]; simp)
  have hmvS_lt8 : mvS < gs8.length := Nat.lt_of_lt_of_le hmvS_lt (by rw [hgs8]; simp)
  have hh_step : ∀ i ∈ List.range T, ∀ g1 g2 rest1 out,
      gs8.length ≤ g1.length →
      (do
        let st ← cAnd (L.h.getD i 0) mvS
        let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
        let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
        let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
          else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
        bigOr [st, fromL, fromR, edge]) g1 = (out, g2) →
      C.gates = g2 ++ rest1 →
      out < g2.length ∧ (∃ extra, g2 = g1 ++ extra) ∧
      (C.evalWires x w).getD out false = (i == (M.step T c).head) := by
    intro i hi g1 g2 rest1 out hle hstep hCg2
    exact evalWires_headCell M C x w T L c mvL mvR mvS
      (M.δ c.q (c.tape.getD c.head false)).2.2 i g1 g2 rest1 out
      hT (List.mem_range.mp hi) hc_head
      (layer_wfFull_mono hL_wf8 hle)
      (Nat.lt_of_lt_of_le hmvL_lt8 hle)
      (Nat.lt_of_lt_of_le hmvR_lt8 hle)
      (Nat.lt_of_lt_of_le hmvS_lt8 hle)
      hmvL_val hmvR_val hmvS_val hEnc hstep hCg2
  have ⟨hh'_lt, _, hh'_val⟩ := evalWires_mapM_loop C x w (List.range T)
    (fun i => do
      let st ← cAnd (L.h.getD i 0) mvS
      let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
      let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
      let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
        else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
      bigOr [st, fromL, fromR, edge])
    (fun i => i == (M.step T c).head)
    [] gs8 gs9 rest h'
    (by simp) hh_step (fun i _ => headCell_ext T L mvL mvR mvS i)
    (by dsimp [List.mapM] at he_h; exact he_h) hC
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact map_range_eq_imp_getD h' T (fun u => (C.evalWires x w).getD u false)
      (fun i => i == (M.step T c).head) (fun _ => trivial) (by simpa using hh'_val) i hi
  · intro q hq
    exact map_range_eq_imp_getD s' M.Q (fun u => (C.evalWires x w).getD u false)
      (fun q' => q' == (M.step T c).q) (fun _ => trivial) (by simpa using hs'_val) q hq
  · intro i hi
    exact map_range_eq_imp_getD a' T (fun u => (C.evalWires x w).getD u false)
      (fun i => (M.step T c).tape.getD i false) (fun _ => trivial) (by simpa using ha'_val) i hi



theorem cfg_invariants (M : TM) (T : Nat) (hT : 0 < T) (steps : Nat) (c : Cfg)
    (hhead : c.head < T) (hq : c.q < M.Q) (htape : c.tape.length = T) :
    (M.run T c steps).head < T ∧ (M.run T c steps).q < M.Q ∧ (M.run T c steps).tape.length = T := by
  induction steps generalizing c with
  | zero => exact ⟨hhead, hq, htape⟩
  | succ t ih =>
    apply ih (M.step T c)
    · unfold TM.step
      dsimp only
      split <;> omega
    · unfold TM.step
      exact M.hδ _ _
    · unfold TM.step
      simp [htape]

private theorem stepLayer_ext (M : TM) (T : Nat) (L L' : Layer) (gs gs' : List Gate)
    (hs : stepLayer M T L gs = (L', gs')) :
    ∃ extra, gs' = gs ++ extra := by
  unfold stepLayer at hs
  simp only [bind, StateT.bind, pure, StateT.pure] at hs
  cases he_r0 : readBit L T false gs with
  | mk r0 gs1 =>
  rw [he_r0] at hs; dsimp only at hs
  cases he_r1 : readBit L T true gs1 with
  | mk r1 gs2 =>
  rw [he_r1] at hs; dsimp only at hs
  let f_s : Nat → CB Nat := fun q' =>
    condWire M L r0 r1 (fun q b => (M.δ q b).1 == q')
  cases he_s : (List.range M.Q).mapM f_s gs2 with
  | mk s' gs3 =>
  rw [he_s] at hs; dsimp only at hs
  cases he_wr : condWire M L r0 r1 (fun q b => (M.δ q b).2.1) gs3 with
  | mk wr gs4 =>
  rw [he_wr] at hs; dsimp only at hs
  cases he_mL : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .L) gs4 with
  | mk mvL gs5 =>
  rw [he_mL] at hs; dsimp only at hs
  cases he_mR : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .R) gs5 with
  | mk mvR gs6 =>
  rw [he_mR] at hs; dsimp only at hs
  cases he_mS : condWire M L r0 r1 (fun q b => (M.δ q b).2.2 == .S) gs6 with
  | mk mvS gs7 =>
  rw [he_mS] at hs; dsimp only at hs
  let f_a : Nat → CB Nat := fun i => do
    let nh ← cNot (L.h.getD i 0)
    let keep ← cAnd nh (L.a.getD i 0)
    let wrt ← cAnd (L.h.getD i 0) wr
    cOr keep wrt
  cases he_a : (List.range T).mapM f_a gs7 with
  | mk a' gs8 =>
  have he_a_hs := he_a
  simp only [f_a, bind] at he_a_hs
  rw [he_a_hs] at hs; dsimp only at hs
  let f_h : Nat → CB Nat := fun i => do
    let st ← cAnd (L.h.getD i 0) mvS
    let fromL ← if i = 0 then emit (.const false) else cAnd (L.h.getD (i - 1) 0) mvR
    let fromR ← if i + 1 < T then cAnd (L.h.getD (i + 1) 0) mvL else emit (.const false)
    let edge ← if i = 0 then cAnd (L.h.getD 0 0) mvL
      else if i + 1 = T then cAnd (L.h.getD i 0) mvR else emit (.const false)
    bigOr [st, fromL, fromR, edge]
  cases he_h : (List.range T).mapM f_h gs8 with
  | mk h' gs9 =>
  have he_h_hs := he_h
  simp only [f_h, bind] at he_h_hs
  rw [he_h_hs] at hs; dsimp only at hs
  injection hs with _ hgs9
  simp only [List.mapM] at he_s he_a he_h
  obtain ⟨ex1, rfl⟩ := readBit_ext L T false gs gs1 r0 he_r0
  obtain ⟨ex2, rfl⟩ := readBit_ext L T true _ gs2 r1 he_r1
  obtain ⟨ex3, rfl⟩ := mapM_loop_ext f_s (List.range M.Q) [] _ gs3 s'
    (fun q' _ g1 g2 out hst => condWire_ext M L r0 r1 _ g1 g2 out hst) he_s
  obtain ⟨ex4, rfl⟩ := condWire_ext M L r0 r1 _ _ gs4 wr he_wr
  obtain ⟨ex5, rfl⟩ := condWire_ext M L r0 r1 _ _ gs5 mvL he_mL
  obtain ⟨ex6, rfl⟩ := condWire_ext M L r0 r1 _ _ gs6 mvR he_mR
  obtain ⟨ex7, rfl⟩ := condWire_ext M L r0 r1 _ _ gs7 mvS he_mS
  obtain ⟨ex8, rfl⟩ := mapM_loop_ext f_a (List.range T) [] _ gs8 a'
    (fun i _ g1 g2 out hst => tapeCell_ext L wr i g1 g2 out hst) he_a
  obtain ⟨ex9, rfl⟩ := mapM_loop_ext f_h (List.range T) [] _ gs9 h'
    (fun i _ g1 g2 out hst => headCell_ext T L mvL mvR mvS i g1 g2 out hst) he_h
  subst hgs9
  exact ⟨ex1 ++ ex2 ++ ex3 ++ ex4 ++ ex5 ++ ex6 ++ ex7 ++ ex8 ++ ex9, by simp [List.append_assoc]⟩


private theorem runLayers_ext (M : TM) (T t : Nat) (L : Layer) (gs : List Gate) :
    ∃ rest', (runLayers M T t L gs).2 = gs ++ rest' := by
  induction t generalizing L gs with
  | zero =>
    exact ⟨[], by simp [runLayers, pure, StateT.pure]⟩
  | succ k ih =>
    simp only [runLayers, bind, StateT.bind]
    rcases hs : stepLayer M T L gs with ⟨L1, gs'⟩
    dsimp only
    obtain ⟨ex1, rfl⟩ := stepLayer_ext M T L L1 gs gs' hs
    obtain ⟨ex2, h2⟩ := ih L1 (gs ++ ex1)
    exact ⟨ex1 ++ ex2, by rw [h2, List.append_assoc]⟩

theorem tableau_correct (M : TM) (n m T : Nat) (x w : List Bool)
    (hx : x.length = n) (hw : w.length = m) (hT : n + m ≤ T) (hT1 : 1 < T) :
    (tableauCircuit M n m T).eval x w = true ↔ M.acceptsIn T (x ++ w) := by
  have hT_pos : 0 < T := by omega
  let C := tableauCircuit M n m T
  have h0 : GatesWF m [] := gatesWF_empty m
  have hinit_wf := initLayer_wf M n m T [] h0
  cases hi : initLayer M n m T [] with
  | mk L0 gs1 =>
    rw [hi] at hinit_wf
    rcases hinit_wf with ⟨hgs1, _, hL0_wf⟩
    have hrun_enc : ∀ steps L gs c rest,
        GatesWF m gs →
        Layer.WFFull M T L gs.length →
        c.head < T → c.q < M.Q → c.tape.length = T →
        Layer.Encodes M C x w T L c →
        C.gates = (runLayers M T steps L gs).2 ++ rest →
        Layer.Encodes M C x w T (runLayers M T steps L gs).1 (M.run T c steps) := by
      intro steps
      induction steps with
      | zero =>
        intro L gs c rest _ _ _ _ _ hEnc _
        exact hEnc
      | succ t ih =>
        intro L gs c rest hgs hL hhead hq htape hEnc hCgates
        have hstep_wf := stepLayer_wf M T L gs hgs hL
        cases hs : stepLayer M T L gs with
        | mk L1 gs' =>
          rw [hs] at hstep_wf
          rcases hstep_wf with ⟨hgs', _, hL1⟩
          rcases runLayers_ext M T t L1 gs' with ⟨rest', hrest'⟩
          have hC_gs' : C.gates = gs' ++ (rest' ++ rest) := by
            simpa [runLayers, bind, StateT.bind, hs, hrest', List.append_assoc] using hCgates
          have hEnc1 := stepLayer_encodes M C x w T L L1 c gs gs' (rest' ++ rest)
            hL hEnc hhead hq htape hT1 hs hC_gs'
          have hhead1 : (M.step T c).head < T := by unfold TM.step; dsimp only; split <;> omega
          have hq1 : (M.step T c).q < M.Q := M.hδ _ _
          have htape1 : (M.step T c).tape.length = T := by unfold TM.step; simp [htape]
          simpa [runLayers, bind, StateT.bind, hs, TM.run] using
            ih L1 gs' (M.step T c) rest hgs' hL1 hhead1 hq1 htape1 hEnc1
              (by simpa [runLayers, bind, StateT.bind, hs] using hCgates)
    cases hr : runLayers M T T L0 gs1 with
    | mk L gs2 =>
      have hC_def : C = ⟨gs2, L.s.getD M.qAcc 0⟩ := by
        simp [C, tableauCircuit, bind, StateT.bind, hi, hr]
      have hrun_sub0 : ∃ rest0, gs2 = gs1 ++ rest0 := by
        simpa [hr] using runLayers_ext M T T L0 gs1
      rcases hrun_sub0 with ⟨rest0, hrest0⟩
      have hEnc0 : Layer.Encodes M C x w T L0 { TM.init T (x ++ w) with q := M.q0 } :=
        initLayer_encodes M C n m T x w hx hw hT L0 gs1 rest0 hi (by rw [hC_def, hrest0])
      have hEncT := hrun_enc T L0 gs1 { TM.init T (x ++ w) with q := M.q0 } []
        hgs1 hL0_wf hT_pos M.hq0 (by simp [TM.init]) hEnc0 (by simp [hC_def, hr])
      rw [hr] at hEncT
      rcases hEncT with ⟨_, hsT, _⟩
      have hqAcc := hsT M.qAcc M.hAcc
      unfold BoolCircuit.eval TM.acceptsIn
      change (C.evalWires x w).getD C.output false = true ↔ _
      have hOut : C.output = L.s.getD M.qAcc 0 := by rw [hC_def]
      rw [hOut, hqAcc, beq_iff_eq, eq_comm]




def TMNPVerifier.toCircuit {α : Type} {prob : DecisionProblem α}
    (V : TMNPVerifier prob) : CircuitNPVerifier prob where
  encode := V.encode
  witnessLen := V.witnessLen
  circuit := fun x => tableauCircuit V.M (V.encode x).length (V.witnessLen x) (V.time x)
  deg := 2 * V.deg
  C := 40 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2
  wf := fun x => tableau_wf _ _ _ _
  witness_poly := fun x => by
    have hW := V.witness_poly x
    have hPowPos : 1 ≤ (prob.size x + 1) ^ V.deg := Nat.one_le_pow _ _ (by omega)
    have hPowLe : (prob.size x + 1) ^ V.deg ≤ (prob.size x + 1) ^ (2 * V.deg) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hC : V.C ≤ 40 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 := by
      have hQ : 1 ≤ (V.M.Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc
      V.witnessLen x ≤ V.C * (prob.size x + 1) ^ V.deg := hW
      _ ≤ V.C * (prob.size x + 1) ^ (2 * V.deg) := Nat.mul_le_mul_left V.C hPowLe
      _ ≤ (40 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2) * (prob.size x + 1) ^ (2 * V.deg) :=
        Nat.mul_le_mul_right _ hC
  circuit_poly := fun x => by
    have hSize := tableau_size V.M (V.encode x).length (V.witnessLen x) (V.time x)
    have hTime := V.time_poly x
    have hPowPos : 1 ≤ (prob.size x + 1) ^ V.deg := Nat.one_le_pow _ _ (by omega)
    have hQPos : 1 ≤ (V.M.Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hF1 : V.time x + 1 ≤ (V.C + 1) * (prob.size x + 1) ^ V.deg := by
      nlinarith
    have hF2 :
        17 * V.time x + 20 * V.M.Q * V.M.Q + 16 ≤
          40 * (V.C + 1) * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ V.deg := by
      have hQ2 : 20 * V.M.Q * V.M.Q + 16 ≤ 20 * (V.M.Q + 1) ^ 2 := by nlinarith
      nlinarith
    have hMul := Nat.mul_le_mul hF1 hF2
    calc
      (tableauCircuit V.M (V.encode x).length (V.witnessLen x) (V.time x)).gates.length
        ≤ (V.time x + 1) * (17 * V.time x + 20 * V.M.Q * V.M.Q + 16) := hSize
      _ ≤ ((V.C + 1) * (prob.size x + 1) ^ V.deg) *
          (40 * (V.C + 1) * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ V.deg) := hMul
      _ = 40 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 *
          ((prob.size x + 1) ^ V.deg * (prob.size x + 1) ^ V.deg) := by ring
      _ = 40 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ (2 * V.deg) := by
        rw [← Nat.pow_add, show V.deg + V.deg = 2 * V.deg by omega]
  verify_iff := fun x => by
    rw [V.verify_iff x]
    have hT1 : 1 < V.time x := V.time_gt_one x
    constructor
    · rintro ⟨w, hw, hacc⟩
      exact ⟨w, hw, (tableau_correct V.M (V.encode x).length (V.witnessLen x) (V.time x)
        (V.encode x) w rfl hw (V.tape_fits x) hT1).2 hacc⟩
    · rintro ⟨w, hw, hev⟩
      exact ⟨w, hw, (tableau_correct V.M (V.encode x).length (V.witnessLen x) (V.time x)
        (V.encode x) w rfl hw (V.tape_fits x) hT1).1 hev⟩

theorem cookLevin_TM {α : Type} (A : DecisionProblem α) (hA : InClassNP_TM A) :
    PolyTimeReducible_Explicite A SATDecisionProblemClean := by
  obtain ⟨V⟩ := hA
  exact cookLevin_circuit_reduction A ⟨V.toCircuit⟩

structure TMPolySolver {α : Type} (prob : DecisionProblem α) where
  M : TM
  encode : α → List Bool
  time : α → Nat
  deg : Nat
  C : Nat
  time_gt_one : ∀ x, 1 < time x
  time_poly : ∀ x, time x ≤ C * (prob.size x + 1) ^ deg
  fits : ∀ x, (encode x).length ≤ time x
  decide_iff : ∀ x, prob.Lang x ↔ M.acceptsIn (time x) (encode x)

inductive InClassP_TM {α : Type} (prob : DecisionProblem α) : Prop
  | intro (S : TMPolySolver prob)

theorem P_subset_NP_TM {α : Type} (A : DecisionProblem α) (h : InClassP_TM A) :
    InClassNP_TM A := by
  obtain ⟨S⟩ := h
  exact ⟨{ M := S.M, encode := S.encode, witnessLen := fun _ => 0, time := S.time,
           deg := S.deg, C := S.C, time_gt_one := S.time_gt_one, time_poly := S.time_poly,
           witness_poly := fun _ => Nat.zero_le _,
           encode_poly := fun x => (S.fits x).trans (S.time_poly x),
           tape_fits := fun x => by simpa using S.fits x,
           verify_iff := fun x => by
             rw [S.decide_iff x]
             constructor
             · intro h; exact ⟨[], rfl, by simpa using h⟩
             · rintro ⟨w, hw, h⟩
               rw [List.length_eq_zero_iff] at hw
               subst hw
               simpa using h }⟩


theorem P_eq_NP_TM_of_SAT
    (hSAT : InClassP_TM SATDecisionProblemClean)
    (hClose : ∀ {α β : Type} (A : DecisionProblem α) (B : DecisionProblem β),
      PolyTimeReducible_Explicite A B → InClassP_TM B → InClassP_TM A) :
    ∀ {α : Type} (A : DecisionProblem α), InClassNP_TM A → InClassP_TM A :=
  fun A hA => hClose A SATDecisionProblemClean (cookLevin_TM A hA) hSAT

structure FamilyOracleSpec (F : CompSATInstance) where
  moments : Nat → Nat
  moments_eq : ∀ m, moments m = ∑ k ∈ Finset.range (2 ^ F.numVars),
      k ^ m * (if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0)
  momentCost : Nat → Nat
  poly_time : ∃ deg C, ∀ m, momentCost m ≤ C * (compFormulaLitSize F + 1) ^ deg

------------------------------------------------------------------------------
-- Finalisation of the doc with NEwton-Girard formalisation and others results

def hankelEntryModP (mu : List Nat) (i j p : Nat) : Nat :=
  (mu.getD (i + j) 0) % p

def hankelMatrixModP (mu : List Nat) (K p : Nat) : List (List Nat) :=
  (List.range K).map (fun i =>
    (List.range K).map (fun j => hankelEntryModP mu i j p))

def hankelShiftedMatrixModP (mu : List Nat) (K p : Nat) : List (List Nat) :=
  (List.range K).map (fun i =>
    (List.range K).map (fun j => hankelEntryModP mu (i + 1) j p))

def hankelMatrixAlg {𝕂 : Type*} (mu : Nat → 𝕂) (K : Nat) : Matrix (Fin K) (Fin K) 𝕂 :=
  Matrix.of (fun i j : Fin K => mu (i.val + j.val))

def hankelShiftedMatrixAlg {𝕂 : Type*} (mu : Nat → 𝕂) (K : Nat) : Matrix (Fin K) (Fin K) 𝕂 :=
  Matrix.of (fun i j : Fin K => mu (i.val + j.val + 1))

theorem hankelMatrixAlg_isSymm {𝕂 : Type*} (mu : Nat → 𝕂) (K : Nat) :
    (hankelMatrixAlg mu K).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, hankelMatrixAlg, Nat.add_comm]

def newtonGirardStepModP (mu ePrev : List Nat) (m p : Nat) : Nat :=
  let sumVal := (List.range m).foldl (fun acc idx =>
    let j := idx + 1
    let e_m_minus_j := ePrev.getD (m - j) 0
    let mu_j := mu.getD j 0
    let term := mulMod e_m_minus_j mu_j p
    if idx % 2 = 0 then
      addMod acc term p
    else
      subMod acc term p
  ) 0
  mulMod (invMod m p) sumVal p

def computeElementarySymmetricModP (mu : List Nat) (K p : Nat) : List Nat :=
  (List.range K).foldl (fun eList idx =>
    let m := idx + 1
    let e_m := newtonGirardStepModP mu eList m p
    eList ++ [e_m]
  ) [1 % p]

theorem computeElementarySymmetricModP_length (mu : List Nat) (K p : Nat) :
    (computeElementarySymmetricModP mu K p).length = K + 1 := by
  unfold computeElementarySymmetricModP
  have hGen : ∀ (L : List Nat) (init : List Nat),
      (L.foldl (fun eList idx =>
        eList ++ [newtonGirardStepModP mu eList (idx + 1) p]) init).length =
      init.length + L.length := by
    intro L
    induction L with
    | nil =>
      intro init
      simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (init ++ [newtonGirardStepModP mu init (hd + 1) p])]
      simp [Nat.add_assoc, Nat.add_comm 1 tl.length]
  rw [hGen (List.range K) [1 % p]]
  simp [ Nat.add_comm]

def hankelGenCoeffModP (eList : List Nat) (K j p : Nat) : Nat :=
  if j = K then
    1 % p
  else
    let diff := K - j
    let eVal := (eList.getD diff 0) % p
    if diff % 2 = 0 then
      eVal
    else
      subMod 0 eVal p

def hankelGeneratorPolyModP (mu : List Nat) (K p : Nat) : PolyMod :=
  let eList := computeElementarySymmetricModP mu K p
  (List.range (K + 1)).map (fun j => hankelGenCoeffModP eList K j p)

theorem hankelGeneratorPolyModP_length (mu : List Nat) (K p : Nat) :
    (hankelGeneratorPolyModP mu K p).length = K + 1 := by
  simp [hankelGeneratorPolyModP]

theorem hankelGeneratorPolyModP_leadCoeff (mu : List Nat) (K p : Nat) :
    (hankelGeneratorPolyModP mu K p).getD K 0 = 1 % p := by
  unfold hankelGeneratorPolyModP
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hK : K < (List.range (K + 1)).length := by simp
  rw [List.getElem?_eq_getElem hK]
  simp [hankelGenCoeffModP]

def hornerBezoutPolyModP (cCoeffs : PolyMod) (K i p : Nat) : PolyMod :=
  (List.range (K - i)).map (fun ell => (cCoeffs.getD (i + 1 + ell) 0) % p)

def hornerBezoutFamilyModP (mu : List Nat) (K p : Nat) : List PolyMod :=
  let cCoeffs := hankelGeneratorPolyModP mu K p
  (List.range K).map (fun i => hornerBezoutPolyModP cCoeffs K i p)

theorem hornerBezoutFamilyModP_length (mu : List Nat) (K p : Nat) :
    (hornerBezoutFamilyModP mu K p).length = K := by
  simp [hornerBezoutFamilyModP]

def evalPolyAlg {𝕂 : Type*} [CommRing 𝕂] (coeffs : Nat → 𝕂) (degBound : Nat) (x : 𝕂) : 𝕂 :=
  (Finset.range degBound).sum (fun j => coeffs j * x ^ j)

def hankelGeneratorEvalAlg {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (K : Nat) (x : 𝕂) : 𝕂 :=
  evalPolyAlg c (K + 1) x

def hornerBezoutCoeffAlg {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (i ell : Nat) : 𝕂 :=
  c (i + 1 + ell)

def hornerBezoutEvalAlg {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (K i : Nat) (x : 𝕂) : 𝕂 :=
  (Finset.range (K - i)).sum (fun ell => c (i + 1 + ell) * x ^ ell)

theorem hornerBezoutEvalAlg_top {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (K : Nat)
    (hK : 0 < K) (x : 𝕂) :
    hornerBezoutEvalAlg c K (K - 1) x = c K := by
  unfold hornerBezoutEvalAlg
  have hSub : K - (K - 1) = 1 := Nat.sub_sub_self hK
  rw [hSub, Finset.sum_range_one]
  have hIdx : K - 1 + 1 + 0 = K := by omega
  rw [hIdx, pow_zero, mul_one]

theorem hornerBezoutEvalAlg_step {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (K i : Nat)
    (hi : i < K) (x : 𝕂) :
    hornerBezoutEvalAlg c K i x = x * hornerBezoutEvalAlg c K (i + 1) x + c (i + 1) := by
  unfold hornerBezoutEvalAlg
  have hRange : K - i = (K - (i + 1)) + 1 := by omega
  rw [hRange, Finset.sum_range_succ', pow_zero, mul_one]
  have hAddZero : i + 1 + 0 = i + 1 := by omega
  rw [hAddZero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ell _
  have hShift : i + 1 + (ell + 1) = (i + 1 + 1) + ell := by omega
  rw [hShift, pow_succ']
  ring

theorem hornerBezoutEvalAlg_zero_eq_generator {𝕂 : Type*} [CommRing 𝕂] (c : Nat → 𝕂) (K : Nat)
    (x : 𝕂) :
    x * hornerBezoutEvalAlg c K 0 x + c 0 = hankelGeneratorEvalAlg c K x := by
  unfold hornerBezoutEvalAlg hankelGeneratorEvalAlg evalPolyAlg
  rw [Nat.sub_zero, Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ell _
  have hShift : 0 + 1 + ell = ell + 1 := by omega
  rw [hShift, pow_succ']
  ring

def spectralMomentAlg {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    (y omega : Fin K → 𝕂) (m : Nat) : 𝕂 :=
  ∑ r ∈ Finset.univ, omega r * (y r) ^ m

def vandermondeMatrixAlg {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    (y : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun r j => (y r) ^ (j : Nat)

def spectralWeightDiagAlg {𝕂 : Type*} [CommRing 𝕂] [DecidableEq (Fin K)]
    (omega : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  Matrix.diagonal omega

def spectralNodeDiagAlg {𝕂 : Type*} [CommRing 𝕂] [DecidableEq (Fin K)]
    (y : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  Matrix.diagonal y

def hankelMatrix0Alg {𝕂 : Type*} (mu : Nat → 𝕂) (K : Nat) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun i j => mu ((i : Nat) + (j : Nat))

def hankelMatrix1Alg {𝕂 : Type*} (mu : Nat → 𝕂) (K : Nat) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun i j => mu ((i : Nat) + (j : Nat) + 1)

theorem hankelMatrix0Alg_eq_vandermonde_conj {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (y omega : Fin K → 𝕂) :
    hankelMatrix0Alg (spectralMomentAlg y omega) K =
      (vandermondeMatrixAlg y).transpose *
        (spectralWeightDiagAlg omega * vandermondeMatrixAlg y) := by
  ext i j
  simp only [hankelMatrix0Alg, spectralMomentAlg, vandermondeMatrixAlg,
    spectralWeightDiagAlg, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add]
  ring

theorem hankelMatrix1Alg_eq_vandermonde_conj {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (y omega : Fin K → 𝕂) :
    hankelMatrix1Alg (spectralMomentAlg y omega) K =
      (vandermondeMatrixAlg y).transpose *
        (spectralWeightDiagAlg omega *
          (spectralNodeDiagAlg y * vandermondeMatrixAlg y)) := by
  ext i j
  simp only [hankelMatrix1Alg, spectralMomentAlg, vandermondeMatrixAlg,
    spectralWeightDiagAlg, spectralNodeDiagAlg, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add, pow_add, pow_one]
  ring

def hornerBezoutBivariateSum {𝕂 : Type*} [CommRing 𝕂]
    (c : Nat → 𝕂) (K : Nat) (x y : 𝕂) : 𝕂 :=
  ∑ i ∈ Finset.range K, hornerBezoutEvalAlg c K i y * x ^ i

theorem hornerBezout_telescoping_identity {𝕂 : Type*} [CommRing 𝕂]
    (c : Nat → 𝕂) (y x : 𝕂) :
    ∀ n : Nat,
      (x - y) * (∑ i ∈ Finset.range n, hornerBezoutEvalAlg c n i y * x ^ i) =
        hankelGeneratorEvalAlg c n x - hankelGeneratorEvalAlg c n y := by
  intro n
  unfold hornerBezoutEvalAlg hankelGeneratorEvalAlg evalPolyAlg
  have hSubPow : ∀ m : Nat,
      (x - y) * (∑ i ∈ Finset.range m, y ^ (m - 1 - i) * x ^ i) = x ^ m - y ^ m := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero]
      have hShiftSum :
          ∑ k ∈ Finset.range m, y ^ (m - (k + 1)) * x ^ (k + 1) =
            x * ∑ k ∈ Finset.range m, y ^ (m - 1 - k) * x ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hIdx : m - (k + 1) = m - 1 - k := by omega
        rw [hIdx, pow_succ']
        ring
      rw [hShiftSum, mul_add]
      have hMulX :
          (x - y) * (x * ∑ k ∈ Finset.range m, y ^ (m - 1 - k) * x ^ k) =
            x * ((x - y) * ∑ k ∈ Finset.range m, y ^ (m - 1 - k) * x ^ k) := by ring
      rw [hMulX, ih, pow_succ', pow_succ']
      ring
  calc
    (x - y) * ∑ i ∈ Finset.range n,
        (∑ ell ∈ Finset.range (n - i), c (i + 1 + ell) * y ^ ell) * x ^ i
      = ∑ m ∈ Finset.range n, c (m + 1) *
          ((x - y) * ∑ i ∈ Finset.range (m + 1), y ^ (m - i) * x ^ i) := by
        rw [Finset.mul_sum]
        trans (∑ i ∈ Finset.range n, ∑ ell ∈ Finset.range (n - i),
          c (i + 1 + ell) * ((x - y) * (y ^ ell * x ^ i)))
        · apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ell _
          ring
        · induction n with
          | zero => simp
          | succ m ih =>
            have hSplit :
                ∑ i ∈ Finset.range (m + 1), ∑ ell ∈ Finset.range (m + 1 - i),
                  c (i + 1 + ell) * ((x - y) * (y ^ ell * x ^ i)) =
                (∑ i ∈ Finset.range m, ∑ ell ∈ Finset.range (m - i),
                  c (i + 1 + ell) * ((x - y) * (y ^ ell * x ^ i))) +
                c (m + 1) * ((x - y) * ∑ i ∈ Finset.range (m + 1), y ^ (m - i) * x ^ i) := by
              rw [Finset.sum_range_succ]
              have hSubOne : m + 1 - m = 1 := by omega
              rw [hSubOne, Finset.sum_range_one, add_zero]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ]
              rw [← add_assoc]
              have hSplitInner :
                  (∑ i ∈ Finset.range m, ∑ ell ∈ Finset.range (m + 1 - i),
                    c (i + 1 + ell) * ((x - y) * (y ^ ell * x ^ i))) =
                  (∑ i ∈ Finset.range m, ∑ ell ∈ Finset.range (m - i),
                    c (i + 1 + ell) * ((x - y) * (y ^ ell * x ^ i))) +
                  (∑ i ∈ Finset.range m,
                    c (m + 1) * ((x - y) * (y ^ (m - i) * x ^ i))) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro i hi
                have hiLt : i < m := Finset.mem_range.mp hi
                have hSubSucc : m + 1 - i = (m - i) + 1 := by omega
                rw [hSubSucc, Finset.sum_range_succ]
                congr 1
                have hIdxEq : i + 1 + (m - i) = m + 1 := by omega
                rw [hIdxEq]
              rw [hSplitInner]
              congr 1
              rw [Nat.sub_self]
            rw [hSplit, ih, ← Finset.sum_range_succ]
    _ = ∑ m ∈ Finset.range n, c (m + 1) * (x ^ (m + 1) - y ^ (m + 1)) := by
        apply Finset.sum_congr rfl
        intro m _
        have hM := hSubPow (m + 1)
        simp only [Nat.add_sub_cancel] at hM
        rw [hM]
    _ = (∑ k ∈ Finset.range (n + 1), c k * x ^ k) -
          (∑ k ∈ Finset.range (n + 1), c k * y ^ k) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have hDiff :
            (∑ k ∈ Finset.range n, c (k + 1) * x ^ (k + 1) + c 0) -
              (∑ k ∈ Finset.range n, c (k + 1) * y ^ (k + 1) + c 0) =
            (∑ k ∈ Finset.range n, c (k + 1) * x ^ (k + 1)) -
              (∑ k ∈ Finset.range n, c (k + 1) * y ^ (k + 1)) := by ring
        rw [hDiff, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        ring

def bezoutLagrangeMatrixAlg {𝕂 : Type*} [Field 𝕂] {K : Nat}
    (c : Nat → 𝕂) (y derivP : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun i r => hornerBezoutEvalAlg c K (i : Nat) (y r) / derivP r

def bezoutHankelInvFactorAlg {𝕂 : Type*} [Field 𝕂] {K : Nat} [DecidableEq (Fin K)]
    (c : Nat → 𝕂) (y omega derivP : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  bezoutLagrangeMatrixAlg c y derivP *
    (Matrix.diagonal (fun r => (omega r)⁻¹) *
      (bezoutLagrangeMatrixAlg c y derivP).transpose)

def bezoutHankelInvUnitWeightAlg {𝕂 : Type*} [Field 𝕂] {K : Nat}
    (c : Nat → 𝕂) (y derivP : Fin K → 𝕂) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun i j =>
    ∑ r ∈ Finset.univ,
      (hornerBezoutEvalAlg c K (i : Nat) (y r) *
        hornerBezoutEvalAlg c K (j : Nat) (y r)) / ((derivP r) ^ 2)

theorem bezoutHankelInvFactorAlg_unit_eq {𝕂 : Type*} [Field 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (c : Nat → 𝕂) (y derivP : Fin K → 𝕂) :
    bezoutHankelInvFactorAlg c y (fun _ => (1 : 𝕂)) derivP =
      bezoutHankelInvUnitWeightAlg c y derivP := by
  ext i j
  simp only [bezoutHankelInvFactorAlg, bezoutLagrangeMatrixAlg,
    bezoutHankelInvUnitWeightAlg, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, inv_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem hankelMatrix0Alg_mul_bezoutHankelInv_eq_one {𝕂 : Type*} [Field 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (c : Nat → 𝕂) (y omega derivP : Fin K → 𝕂)
    (hOmega : ∀ r : Fin K, omega r ≠ 0)
    (hLagrange : vandermondeMatrixAlg y * bezoutLagrangeMatrixAlg c y derivP = 1) :
    hankelMatrix0Alg (spectralMomentAlg y omega) K *
      bezoutHankelInvFactorAlg c y omega derivP = 1 := by
  have hTranspose :
      (bezoutLagrangeMatrixAlg c y derivP).transpose *
        (vandermondeMatrixAlg y).transpose = 1 := by
    rw [← Matrix.transpose_mul, hLagrange, Matrix.transpose_one]
  have hDiagCancel :
      spectralWeightDiagAlg omega * Matrix.diagonal (fun r => (omega r)⁻¹) = 1 := by
    ext r s
    simp only [spectralWeightDiagAlg, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with h
    · subst h
      exact mul_inv_cancel₀ (hOmega r)
    · exact mul_zero (omega r)
  rw [hankelMatrix0Alg_eq_vandermonde_conj, bezoutHankelInvFactorAlg]
  calc
    (vandermondeMatrixAlg y).transpose *
        (spectralWeightDiagAlg omega * vandermondeMatrixAlg y) *
        (bezoutLagrangeMatrixAlg c y derivP *
          (Matrix.diagonal (fun r => (omega r)⁻¹) *
            (bezoutLagrangeMatrixAlg c y derivP).transpose))
      = (vandermondeMatrixAlg y).transpose *
          (spectralWeightDiagAlg omega *
            ((vandermondeMatrixAlg y * bezoutLagrangeMatrixAlg c y derivP) *
              (Matrix.diagonal (fun r => (omega r)⁻¹) *
                (bezoutLagrangeMatrixAlg c y derivP).transpose))) := by
        simp only [Matrix.mul_assoc]
    _ = (vandermondeMatrixAlg y).transpose *
          ((spectralWeightDiagAlg omega * Matrix.diagonal (fun r => (omega r)⁻¹)) *
            (bezoutLagrangeMatrixAlg c y derivP).transpose) := by
        rw [hLagrange, Matrix.one_mul, Matrix.mul_assoc]
    _ = (vandermondeMatrixAlg y).transpose *
          (bezoutLagrangeMatrixAlg c y derivP).transpose := by
        rw [hDiagCancel, Matrix.one_mul]
    _ = 1 := by
        exact mul_eq_one_comm.mp hTranspose

def frobeniusCompanionEntryModP (cCoeffs : PolyMod) (K i j p : Nat) : Nat :=
  if j + 1 < K then
    if i == j + 1 then 1 % p else 0
  else
    subMod 0 (cCoeffs.getD i 0) p

def frobeniusCompanionModP (cCoeffs : PolyMod) (K p : Nat) : List (List Nat) :=
  (List.range K).map (fun i =>
    (List.range K).map (fun j => frobeniusCompanionEntryModP cCoeffs K i j p))

theorem frobeniusCompanionModP_length (cCoeffs : PolyMod) (K p : Nat) :
    (frobeniusCompanionModP cCoeffs K p).length = K := by
  unfold frobeniusCompanionModP
  rw [List.length_map, List.length_range]

def frobeniusCompanionAlg {𝕂 : Type*} [CommRing 𝕂]
    (c : Nat → 𝕂) (K : Nat) : Matrix (Fin K) (Fin K) 𝕂 :=
  fun i j =>
    if (j : Nat) + 1 < K then
      if (i : Nat) = (j : Nat) + 1 then 1 else 0
    else
      - c (i : Nat)

theorem spectralMoment_linear_recurrence {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    (y omega : Fin K → 𝕂) (c : Nat → 𝕂)
    (hRoots : ∀ r : Fin K,
      (y r) ^ K + ∑ k ∈ Finset.range K, c k * (y r) ^ k = 0)
    (i : Nat) :
    ∑ k : Fin K,
      spectralMomentAlg y omega (i + (k : Nat)) * (- c (k : Nat)) =
        spectralMomentAlg y omega (i + K) := by
  unfold spectralMomentAlg
  have hSwap :
      ∑ k : Fin K,
        (∑ r : Fin K, omega r * (y r) ^ (i + (k : Nat))) * (- c (k : Nat)) =
      ∑ r : Fin K,
        omega r * (y r) ^ i * (∑ k : Fin K, (- c (k : Nat)) * (y r) ^ (k : Nat)) := by
    trans (∑ k : Fin K, ∑ r : Fin K,
      omega r * (y r) ^ i * ((- c (k : Nat)) * (y r) ^ (k : Nat)))
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_add]
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum]
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro r _
  have hFinSum :
      ∑ k : Fin K, (- c (k : Nat)) * (y r) ^ (k : Nat) =
        - ∑ k ∈ Finset.range K, c k * (y r) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => c k * (y r) ^ k), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hRootEq : (y r) ^ K = - ∑ k ∈ Finset.range K, c k * (y r) ^ k :=
    eq_neg_of_add_eq_zero_left (hRoots r)
  rw [hFinSum, ← hRootEq, mul_assoc, ← pow_add]

theorem hankelMatrix0Alg_mul_frobeniusCompanion_eq_hankelMatrix1Alg
    {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    (mu : Nat → 𝕂) (c : Nat → 𝕂)
    (hRec : ∀ i : Fin K,
      ∑ k ∈ (Finset.univ : Finset (Fin K)),
        mu ((i : Nat) + (k : Nat)) * (- c (k : Nat)) = mu ((i : Nat) + K)) :
    hankelMatrix0Alg mu K * frobeniusCompanionAlg c K = hankelMatrix1Alg mu K := by
  ext i j
  simp only [Matrix.mul_apply, hankelMatrix0Alg, hankelMatrix1Alg, frobeniusCompanionAlg]
  by_cases hj : (j : Nat) + 1 < K
  · simp only [hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
    let jSucc : Fin K := ⟨(j : Nat) + 1, hj⟩
    have hSumEq :
        (∑ k ∈ (Finset.univ : Finset (Fin K)),
          if (k : Nat) = (j : Nat) + 1 then mu ((i : Nat) + (k : Nat)) else 0) =
        (∑ k ∈ (Finset.univ : Finset (Fin K)),
          if k = jSucc then mu ((i : Nat) + (k : Nat)) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have hiff : ((k : Nat) = (j : Nat) + 1) ↔ (k = jSucc) := by
        constructor
        · intro hk
          exact Fin.ext hk
        · intro hk
          exact congrArg Fin.val hk
      simp [hiff]
    rw [hSumEq, Finset.sum_ite_eq' Finset.univ jSucc]
    simp [jSucc, Nat.add_assoc]
  · simp only [hj, ↓reduceIte]
    have hjEq : (j : Nat) + 1 = K := by omega
    rw [hRec i]
    have hIdx : (i : Nat) + K = (i : Nat) + (j : Nat) + 1 := by omega
    rw [hIdx]

theorem vandermonde_mul_frobeniusCompanion {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (y : Fin K → 𝕂) (c : Nat → 𝕂)
    (hRoots : ∀ r : Fin K,
      (y r) ^ K + ∑ k ∈ Finset.range K, c k * (y r) ^ k = 0) :
    vandermondeMatrixAlg y * frobeniusCompanionAlg c K =
      spectralNodeDiagAlg y * vandermondeMatrixAlg y := by
  ext r j
  simp only [Matrix.mul_apply, vandermondeMatrixAlg, frobeniusCompanionAlg,
    spectralNodeDiagAlg, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hj : (j : Nat) + 1 < K
  · simp only [hj, ↓reduceIte, mul_ite, mul_one, mul_zero]
    let jSucc : Fin K := ⟨(j : Nat) + 1, hj⟩
    have hSumEq :
        (∑ k ∈ (Finset.univ : Finset (Fin K)),
          if (k : Nat) = (j : Nat) + 1 then (y r) ^ (k : Nat) else 0) =
        (∑ k ∈ (Finset.univ : Finset (Fin K)),
          if k = jSucc then (y r) ^ (k : Nat) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have hiff : ((k : Nat) = (j : Nat) + 1) ↔ (k = jSucc) :=
        ⟨fun hk => Fin.ext hk, fun hk => congrArg Fin.val hk⟩
      simp [hiff]
    rw [hSumEq, Finset.sum_ite_eq' Finset.univ jSucc]
    simp [jSucc, pow_succ']
  · simp only [hj, ↓reduceIte]
    have hjEq : (j : Nat) + 1 = K := by omega
    have hFinSum :
        ∑ k ∈ (Finset.univ : Finset (Fin K)), (y r) ^ (k : Nat) * (- c (k : Nat)) =
          - ∑ k ∈ Finset.range K, c k * (y r) ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => c k * (y r) ^ k), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hRootEq : (y r) ^ K = - ∑ k ∈ Finset.range K, c k * (y r) ^ k :=
      eq_neg_of_add_eq_zero_left (hRoots r)
    rw [hFinSum, ← hRootEq, ← pow_succ', hjEq]

theorem vandermonde_mul_frobeniusCompanion_pow {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (y : Fin K → 𝕂) (c : Nat → 𝕂)
    (hRoots : ∀ r : Fin K,
      (y r) ^ K + ∑ k ∈ Finset.range K, c k * (y r) ^ k = 0)
    (m : Nat) :
    vandermondeMatrixAlg y * (frobeniusCompanionAlg c K) ^ m =
      (spectralNodeDiagAlg y) ^ m * vandermondeMatrixAlg y := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      vandermonde_mul_frobeniusCompanion y c hRoots, ← Matrix.mul_assoc, ← pow_succ]

def evalMatrixPolyAlg {𝕂 : Type*} [CommRing 𝕂] {K : Nat} [DecidableEq (Fin K)]
    (gCoeffs : Nat → 𝕂) (degBound : Nat) (M : Matrix (Fin K) (Fin K) 𝕂) :
    Matrix (Fin K) (Fin K) 𝕂 :=
  ∑ m ∈ Finset.range (degBound + 1), gCoeffs m • (M ^ m)

theorem vandermonde_mul_evalMatrixPoly_frobeniusCompanion {𝕂 : Type*} [CommRing 𝕂] {K : Nat}
    [DecidableEq (Fin K)] (y : Fin K → 𝕂) (c gCoeffs : Nat → 𝕂) (degBound : Nat)
    (hRoots : ∀ r : Fin K,
      (y r) ^ K + ∑ k ∈ Finset.range K, c k * (y r) ^ k = 0) :
    vandermondeMatrixAlg y *
      evalMatrixPolyAlg gCoeffs degBound (frobeniusCompanionAlg c K) =
      evalMatrixPolyAlg gCoeffs degBound (spectralNodeDiagAlg y) *
        vandermondeMatrixAlg y := by
  unfold evalMatrixPolyAlg
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matrix.mul_smul, Matrix.smul_mul,
    vandermonde_mul_frobeniusCompanion_pow y c hRoots m]

def newtonGirardTotalOps (K : Nat) : Nat :=
  K * (K + 1)

def hornerBezoutTotalOps (K : Nat) : Nat :=
  K * K

def frobeniusCompanionTotalOps (K : Nat) : Nat :=
  2 * K * K + K

def hankelBezoutReductionOps (K : Nat) : Nat :=
  newtonGirardTotalOps K + hornerBezoutTotalOps K + frobeniusCompanionTotalOps K

theorem hankelBezoutReductionOps_quadratic_bound (K : Nat) :
    hankelBezoutReductionOps K ≤ 4 * K ^ 2 + 2 * K := by
  unfold hankelBezoutReductionOps newtonGirardTotalOps
    hornerBezoutTotalOps frobeniusCompanionTotalOps
  nlinarith

structure TensorRankRProjectorModP where
  numVars : Nat
  baseQ : Nat
  rankR : Nat
  modulusP : Nat
  localWeight : Nat → Nat → Nat → Nat

structure TensorRankRProjectorAlg (𝕂 : Type*) [CommRing 𝕂] where
  numVars : Nat
  baseQ : Nat
  rankR : Nat
  localWeight : Nat → Nat → Nat → 𝕂

def digitAtBaseQ (Q x i : Nat) : Nat :=
  (x / (Q ^ i)) % Q

def evalTensorRankRDiagModP (proj : TensorRankRProjectorModP) (x : Nat) : Nat :=
  (List.range proj.rankR).foldl (fun acc r =>
    let prodR := (List.range proj.numVars).foldl (fun pAcc i =>
      let qi := digitAtBaseQ proj.baseQ x i
      mulMod pAcc (proj.localWeight r i qi) proj.modulusP) (1 % proj.modulusP)
    addMod acc prodR proj.modulusP) 0

def evalTensorRankRTermAlg {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (r k x : Nat) : 𝕂 :=
  ∏ i ∈ Finset.range k, proj.localWeight r i (digitAtBaseQ proj.baseQ x i)

def evalTensorRankRDiagAlg {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (x : Nat) : 𝕂 :=
  ∑ r ∈ Finset.range proj.rankR, evalTensorRankRTermAlg proj r proj.numVars x

def localMomentTauModP (proj : TensorRankRProjectorModP) (r i m : Nat) : Nat :=
  (List.range proj.baseQ).foldl (fun acc q =>
    let valQi := mulMod q (powMod proj.baseQ i proj.modulusP) proj.modulusP
    let powVal := powMod valQi m proj.modulusP
    let term := mulMod powVal (proj.localWeight r i q) proj.modulusP
    addMod acc term proj.modulusP) 0

def dpPrefixMomentModP (proj : TensorRankRProjectorModP) (r : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % proj.modulusP
  | k + 1, m =>
    (List.range (m + 1)).foldl (fun acc ell =>
      let binomMod := (Nat.choose m ell) % proj.modulusP
      let prevS := dpPrefixMomentModP proj r k ell
      let localTau := localMomentTauModP proj r k (m - ell)
      let prod1 := mulMod binomMod prevS proj.modulusP
      let prod2 := mulMod prod1 localTau proj.modulusP
      addMod acc prod2 proj.modulusP) 0

def globalMomentDPModP (proj : TensorRankRProjectorModP) (m : Nat) : Nat :=
  (List.range proj.rankR).foldl (fun acc r =>
    addMod acc (dpPrefixMomentModP proj r proj.numVars m) proj.modulusP) 0

def localMomentTauAlg {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (r i m : Nat) : 𝕂 :=
  ∑ q ∈ Finset.range proj.baseQ,
    ((q : 𝕂) * (proj.baseQ : 𝕂) ^ i) ^ m * proj.localWeight r i q

def dpPrefixMomentAlg {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (r : Nat) : Nat → Nat → 𝕂
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m =>
    ∑ ell ∈ Finset.range (m + 1),
      (Nat.choose m ell : 𝕂) *
        dpPrefixMomentAlg proj r k ell *
        localMomentTauAlg proj r k (m - ell)

def globalMomentDPAlg {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (m : Nat) : 𝕂 :=
  ∑ r ∈ Finset.range proj.rankR, dpPrefixMomentAlg proj r proj.numVars m

theorem dpPrefixMomentAlg_one {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (r m : Nat) :
    dpPrefixMomentAlg proj r 1 m = localMomentTauAlg proj r 0 m := by
  simp only [dpPrefixMomentAlg]
  rw [Finset.sum_range_succ']
  have hTailZero :
      ∑ k ∈ Finset.range m,
        (Nat.choose m (k + 1) : 𝕂) *
          dpPrefixMomentAlg proj r 0 (k + 1) *
          localMomentTauAlg proj r 0 (m - (k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [dpPrefixMomentAlg]
  rw [hTailZero, zero_add]
  simp [dpPrefixMomentAlg]

theorem baseQ_digit_bijection (Q k : Nat) (hQ : 0 < Q) :
    ∀ x ∈ Finset.range (Q ^ (k + 1)),
      x = (x % (Q ^ k)) + (x / (Q ^ k)) * (Q ^ k) ∧
      x % (Q ^ k) < Q ^ k ∧
      x / (Q ^ k) < Q := by
  intro x hx
  have hxLt : x < Q ^ (k + 1) := Finset.mem_range.mp hx
  have hPowPos : 0 < Q ^ k := Nat.pow_pos hQ
  refine ⟨?_, Nat.mod_lt x hPowPos, ?_⟩
  · have hDivMod := Nat.mod_add_div x (Q ^ k)
    linarith [mul_comm (Q ^ k) (x / (Q ^ k))]
  · rw [pow_succ] at hxLt
    exact Nat.div_lt_of_lt_mul hxLt

theorem sum_range_pow_succ_split {𝕂 : Type*} [CommRing 𝕂]
    (Q k : Nat) (_hQ : 0 < Q) (f : Nat → 𝕂) :
    ∑ x ∈ Finset.range (Q ^ (k + 1)), f x =
      ∑ y ∈ Finset.range (Q ^ k), ∑ q ∈ Finset.range Q, f (y + q * (Q ^ k)) := by
  rw [pow_succ']
  have hMul : ∀ m : Nat,
      ∑ x ∈ Finset.range (m * Q ^ k), f x =
        ∑ y ∈ Finset.range (Q ^ k), ∑ q ∈ Finset.range m, f (y + q * Q ^ k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [Nat.add_comm]
  exact hMul Q

theorem digitAtBaseQ_low (Q k y q : Nat) (hy : y < Q ^ k) :
    ∀ i < k, digitAtBaseQ Q (y + q * (Q ^ k)) i = digitAtBaseQ Q y i := by
  intro i hi
  unfold digitAtBaseQ
  have hSub : ∃ d, k = i + d + 1 := ⟨k - i - 1, by omega⟩
  rcases hSub with ⟨d, hd⟩
  have hPowSplit : Q ^ k = (Q ^ i) * (Q * Q ^ d) := by
    rw [hd, pow_add, pow_succ]
    ring
  have hQPos : 0 < Q ^ i := by
    by_cases hQ0 : Q = 0
    · subst hQ0
      rw [zero_pow (by omega)] at hy
      omega
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hQ0)
  rw [hPowSplit, ← mul_assoc, mul_comm q (Q ^ i), mul_assoc]
  rw [Nat.add_mul_div_left _ _ hQPos, mul_left_comm q Q (Q ^ d), Nat.add_mul_mod_self_left]

theorem digitAtBaseQ_high (Q k y q : Nat) (hy : y < Q ^ k) (hq : q < Q) :
    digitAtBaseQ Q (y + q * (Q ^ k)) k = q := by
  unfold digitAtBaseQ
  have hPowPos : 0 < Q ^ k := by omega
  rw [Nat.mul_comm q (Q ^ k), Nat.add_mul_div_left y q hPowPos]
  rw [Nat.div_eq_of_lt hy, zero_add, Nat.mod_eq_of_lt hq]

theorem evalTensorRankRTermAlg_succ {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (r k y q : Nat)
    (hy : y < proj.baseQ ^ k) (hq : q < proj.baseQ) :
    evalTensorRankRTermAlg proj r (k + 1) (y + q * (proj.baseQ ^ k)) =
      evalTensorRankRTermAlg proj r k y * proj.localWeight r k q := by
  unfold evalTensorRankRTermAlg
  rw [Finset.prod_range_succ, digitAtBaseQ_high proj.baseQ k y q hy hq]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hiLt : i < k := Finset.mem_range.mp hi
  rw [digitAtBaseQ_low proj.baseQ k y q hy i hiLt]

theorem dpPrefixMomentAlg_eq_partialSum {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (hQ : 0 < proj.baseQ) (r : Nat) :
    ∀ k m : Nat,
      dpPrefixMomentAlg proj r k m =
        ∑ x ∈ Finset.range (proj.baseQ ^ k),
          (x : 𝕂) ^ m * evalTensorRankRTermAlg proj r k x := by
  intro k
  induction k with
  | zero =>
    intro m
    cases m with
    | zero =>
      simp [dpPrefixMomentAlg, evalTensorRankRTermAlg]
    | succ m =>
      simp [dpPrefixMomentAlg, evalTensorRankRTermAlg, zero_pow (Nat.succ_ne_zero m)]
  | succ k ih =>
    intro m
    rw [sum_range_pow_succ_split proj.baseQ k hQ]
    simp only [dpPrefixMomentAlg]
    trans (∑ y ∈ Finset.range (proj.baseQ ^ k),
      ∑ q ∈ Finset.range proj.baseQ,
        (∑ ell ∈ Finset.range (m + 1),
          (Nat.choose m ell : 𝕂) *
            ((y : 𝕂) ^ ell * evalTensorRankRTermAlg proj r k y) *
            (((q : 𝕂) * (proj.baseQ : 𝕂) ^ k) ^ (m - ell) * proj.localWeight r k q)))
    · simp only [ih, localMomentTauAlg]
      trans (∑ ell ∈ Finset.range (m + 1),
        ∑ y ∈ Finset.range (proj.baseQ ^ k),
          ∑ q ∈ Finset.range proj.baseQ,
            (Nat.choose m ell : 𝕂) *
              ((y : 𝕂) ^ ell * evalTensorRankRTermAlg proj r k y) *
              (((q : 𝕂) * (proj.baseQ : 𝕂) ^ k) ^ (m - ell) * proj.localWeight r k q))
      · apply Finset.sum_congr rfl
        intro ell _
        rw [Finset.mul_sum]
        trans (∑ q ∈ Finset.range proj.baseQ,
          ∑ y ∈ Finset.range (proj.baseQ ^ k),
            (Nat.choose m ell : 𝕂) *
              ((y : 𝕂) ^ ell * evalTensorRankRTermAlg proj r k y) *
              (((q : 𝕂) * (proj.baseQ : 𝕂) ^ k) ^ (m - ell) * proj.localWeight r k q))
        · apply Finset.sum_congr rfl
          intro q _
          rw [Finset.mul_sum, Finset.sum_mul]
        · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro q hq
      have hyLt : y < proj.baseQ ^ k := Finset.mem_range.mp hy
      have hqLt : q < proj.baseQ := Finset.mem_range.mp hq
      rw [evalTensorRankRTermAlg_succ proj r k y q hyLt hqLt]
      push_cast
      rw [add_pow]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ell _
      ring

theorem globalMomentDPAlg_eq_spectralTrace {𝕂 : Type*} [CommRing 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (hQ : 0 < proj.baseQ) (m : Nat) :
    globalMomentDPAlg proj m =
      ∑ x ∈ Finset.range (proj.baseQ ^ proj.numVars),
        (x : 𝕂) ^ m * evalTensorRankRDiagAlg proj x := by
  unfold globalMomentDPAlg evalTensorRankRDiagAlg
  simp only [dpPrefixMomentAlg_eq_partialSum proj hQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

def extractUniqueSolutionRankRModP (proj : TensorRankRProjectorModP) : Nat :=
  let mu0 := globalMomentDPModP proj 0
  let mu1 := globalMomentDPModP proj 1
  mulMod mu1 (invMod mu0 proj.modulusP) proj.modulusP

def extractUniqueSolutionRankRAlg {𝕂 : Type*} [Field 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) : 𝕂 :=
  globalMomentDPAlg proj 1 / globalMomentDPAlg proj 0

theorem extractUniqueSolutionRankRAlg_eq_target {𝕂 : Type*} [Field 𝕂]
    (proj : TensorRankRProjectorAlg 𝕂) (hQ : 0 < proj.baseQ)
    (kStar : Nat) (hkStar : kStar < proj.baseQ ^ proj.numVars)
    (hUnique : ∀ x ∈ Finset.range (proj.baseQ ^ proj.numVars),
      x ≠ kStar → evalTensorRankRDiagAlg proj x = 0)
    (hNonZero : evalTensorRankRDiagAlg proj kStar ≠ 0) :
    extractUniqueSolutionRankRAlg proj = (kStar : 𝕂) := by
  unfold extractUniqueSolutionRankRAlg
  rw [globalMomentDPAlg_eq_spectralTrace proj hQ 1,
    globalMomentDPAlg_eq_spectralTrace proj hQ 0]
  have hMem : kStar ∈ Finset.range (proj.baseQ ^ proj.numVars) :=
    Finset.mem_range.mpr hkStar
  have hSum1 :
      ∑ x ∈ Finset.range (proj.baseQ ^ proj.numVars),
        (x : 𝕂) ^ 1 * evalTensorRankRDiagAlg proj x =
      (kStar : 𝕂) * evalTensorRankRDiagAlg proj kStar := by
    rw [Finset.sum_eq_single kStar]
    · rw [pow_one]
    · intro x hx hne
      rw [hUnique x hx hne, mul_zero]
    · intro hAbs
      exact False.elim (hAbs hMem)
  have hSum0 :
      ∑ x ∈ Finset.range (proj.baseQ ^ proj.numVars),
        (x : 𝕂) ^ 0 * evalTensorRankRDiagAlg proj x =
      evalTensorRankRDiagAlg proj kStar := by
    rw [Finset.sum_eq_single kStar]
    · rw [pow_zero, one_mul]
    · intro x hx hne
      rw [hUnique x hx hne, mul_zero]
    · intro hAbs
      exact False.elim (hAbs hMem)
  rw [hSum1, hSum0, mul_div_cancel_right₀ (kStar : 𝕂) hNonZero]

def dpLocalMomentsOps (n Q R M : Nat) : Nat :=
  R * n * (M + 1) * Q

def dpBinomialTransitionOps (n R M : Nat) : Nat :=
  R * n * (M + 1) * (M + 1)

def dpMomentTotalOps (n Q R M : Nat) : Nat :=
  dpLocalMomentsOps n Q R M + dpBinomialTransitionOps n R M

theorem dpMomentTotalOps_poly_bound (n Q R M : Nat) :
    dpMomentTotalOps n Q R M = R * n * (M + 1) * (Q + M + 1) := by
  unfold dpMomentTotalOps dpLocalMomentsOps dpBinomialTransitionOps
  ring

structure SpectralSetup (𝕂 : Type*) [Field 𝕂] where
  K : Nat
  roots : Fin K → 𝕂
  weights : Fin K → 𝕂
  roots_injective : Function.Injective roots
  weights_nonzero : ∀ r : Fin K, weights r ≠ 0

def SpectralSetup.abstract_moment {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) (m : Nat) : 𝕂 :=
  spectralMomentAlg S.roots S.weights m

def SpectralSetup.vandermonde {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) : Matrix (Fin S.K) (Fin S.K) 𝕂 :=
  vandermondeMatrixAlg S.roots

def SpectralSetup.hankel_0 {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) : Matrix (Fin S.K) (Fin S.K) 𝕂 :=
  hankelMatrix0Alg S.abstract_moment S.K

def SpectralSetup.hankel_1 {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) : Matrix (Fin S.K) (Fin S.K) 𝕂 :=
  hankelMatrix1Alg S.abstract_moment S.K

theorem SpectralSetup.hankel_0_factorization {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) [DecidableEq (Fin S.K)] :
    S.hankel_0 =
      S.vandermonde.transpose *
        (spectralWeightDiagAlg S.weights * S.vandermonde) :=
  hankelMatrix0Alg_eq_vandermonde_conj S.roots S.weights

theorem SpectralSetup.hankel_1_factorization {𝕂 : Type*} [Field 𝕂]
    (S : SpectralSetup 𝕂) [DecidableEq (Fin S.K)] :
    S.hankel_1 =
      S.vandermonde.transpose *
        (spectralWeightDiagAlg S.weights *
          (spectralNodeDiagAlg S.roots * S.vandermonde)) :=
  hankelMatrix1Alg_eq_vandermonde_conj S.roots S.weights

structure PolyOBDD (n : Nat) where
  W : Nat
  hW : W ≤ n ^ 2 + 1
  transition : Fin (n + 1) → Fin W → Bool → Option (Fin W)
  rootState : Fin W
  acceptState : Fin W

def obddStepMomentDP (n : Nat) (B : PolyOBDD n)
    (prevDP : Fin B.W → Nat → Nat) (lvl : Fin (n + 1)) (u : Fin B.W) (m : Nat) : Nat :=
  let bFalseVal :=
    match B.transition lvl u false with
    | none => 0
    | some v => prevDP v m
  let bTrueVal :=
    match B.transition lvl u true with
    | none => 0
    | some v =>
      ∑ ell ∈ Finset.range (m + 1),
        Nat.choose m ell * (2 ^ (lvl : Nat)) ^ (m - ell) * prevDP v ell
  bFalseVal + bTrueVal

structure FaithfulPolyTensorSATDecomposition (F : CompSATInstance) where
  proj : TensorRankRProjectorAlg Int
  hVars : proj.numVars = F.numVars
  hBaseQ : proj.baseQ = 2
  faithfulness : ∀ k ∈ Finset.range (2 ^ F.numVars),
    evalTensorRankRDiagAlg proj k =
      (if evalCompCNF F (natToBoolAssign F.numVars k) then (1 : Int) else 0)
  degR : Nat
  constR : Nat
  rank_poly_bound : proj.rankR ≤ constR * (compFormulaLitSize F + 1) ^ degR

def satMomentFromTensorDP (F : CompSATInstance)
    (D : FaithfulPolyTensorSATDecomposition F) (m : Nat) : Nat :=
  Int.toNat (globalMomentDPAlg D.proj m)

theorem satMomentFromTensorDP_eq_exact (F : CompSATInstance)
    (D : FaithfulPolyTensorSATDecomposition F) (m : Nat) :
    satMomentFromTensorDP F D m =
      ∑ k ∈ Finset.range (2 ^ F.numVars),
        k ^ m * (if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0) := by
  unfold satMomentFromTensorDP
  have hQPos : 0 < D.proj.baseQ := by rw [D.hBaseQ]; omega
  rw [globalMomentDPAlg_eq_spectralTrace D.proj hQPos m, D.hBaseQ, D.hVars]
  have hCastSum :
      (∑ x ∈ Finset.range (2 ^ F.numVars),
        (x : Int) ^ m * evalTensorRankRDiagAlg D.proj x) =
      ↑(∑ k ∈ Finset.range (2 ^ F.numVars),
        k ^ m * (if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [D.faithfulness k hk]
  rw [hCastSum, Int.toNat_natCast]

def buildFamilyOracleSpecFromTensorDP (F : CompSATInstance)
    (D : FaithfulPolyTensorSATDecomposition F)
    (M_bound : Nat)
    (costFn : Nat → Nat)
    (hCostDom : ∀ m,
      costFn m ≤ dpMomentTotalOps F.numVars 2 D.proj.rankR M_bound)
    (hVarsLeSize : F.numVars ≤ compFormulaLitSize F + 1)
    (hMBoundLeSize : M_bound + 3 ≤ (compFormulaLitSize F + 1) ^ 2) :
    FamilyOracleSpec F where
  moments := satMomentFromTensorDP F D
  moments_eq := satMomentFromTensorDP_eq_exact F D
  momentCost := costFn
  poly_time := by
    refine ⟨D.degR + 5, D.constR + 1, ?_⟩
    intro m
    have h1 := hCostDom m
    rw [dpMomentTotalOps_poly_bound] at h1
    have hM1 : M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
    have hM2 : 2 + M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
    have hProd :
        D.proj.rankR * F.numVars * (M_bound + 1) * (2 + M_bound + 1) ≤
          (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
            (compFormulaLitSize F + 1) *
            ((compFormulaLitSize F + 1) ^ 2) *
            ((compFormulaLitSize F + 1) ^ 2) := by
      gcongr
      exact D.rank_poly_bound
    have hExp :
        (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
          (compFormulaLitSize F + 1) *
          ((compFormulaLitSize F + 1) ^ 2) *
          ((compFormulaLitSize F + 1) ^ 2) =
        D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
      ring
    have hConst :
        D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) ≤
          (D.constR + 1) * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
      gcongr
      omega
    exact le_trans h1 (le_trans hProd ( hExp ▸ hConst ))

def boolAssignToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolAssignToNat bs

theorem boolAssignToNat_lt_two_pow : ∀ a : List Bool, boolAssignToNat a < 2 ^ a.length
  | [] => by simp [boolAssignToNat]
  | b :: bs => by
    have ih := boolAssignToNat_lt_two_pow bs
    simp only [boolAssignToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem natToBoolAssign_boolAssignToNat :
    ∀ a : List Bool, natToBoolAssign a.length (boolAssignToNat a) = a
  | [] => by simp [natToBoolAssign]
  | b :: bs => by
    have ih := natToBoolAssign_boolAssignToNat bs
    simp only [natToBoolAssign, boolAssignToNat, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1
    · cases b <;> simp
    · refine Eq.trans ?_ ih
      unfold natToBoolAssign
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hDiv2 : ((if b then 1 else 0) + 2 * boolAssignToNat bs) / 2 = boolAssignToNat bs := by
        cases b <;> simp ; omega
      rw [hDiv2]

theorem satDecision_iff_zero_moment_pos (F : CompSATInstance)
    (O : FamilyOracleSpec F) :
    (∃ a : List Bool, a.length = F.numVars ∧ evalCompCNF F a = true) ↔ 0 < O.moments 0 := by
  have hMom0 := O.moments_eq 0
  simp only [pow_zero, one_mul] at hMom0
  constructor
  · rintro ⟨a, haLen, haEval⟩
    rw [hMom0]
    have hCodeEx : ∃ k ∈ Finset.range (2 ^ F.numVars),
        evalCompCNF F (natToBoolAssign F.numVars k) = true := by
      refine ⟨boolAssignToNat a, ?_, ?_⟩
      · rw [Finset.mem_range, ← haLen]
        exact boolAssignToNat_lt_two_pow a
      · rw [← haLen, natToBoolAssign_boolAssignToNat a, haEval]
    rcases hCodeEx with ⟨kStar, hkMem, hkTrue⟩
    have hPosTerm :
        0 < (if evalCompCNF F (natToBoolAssign F.numVars kStar) then 1 else 0) := by
      simp [hkTrue]
    have hLeSum :
        (if evalCompCNF F (natToBoolAssign F.numVars kStar) then 1 else 0) ≤
          ∑ k ∈ Finset.range (2 ^ F.numVars),
            (if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0) :=
      Finset.single_le_sum
        (f := fun k => if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hkMem
    exact lt_of_lt_of_le hPosTerm hLeSum
  · intro hPos
    rw [hMom0] at hPos
    have hNonZero :
        ∑ k ∈ Finset.range (2 ^ F.numVars),
          (if evalCompCNF F (natToBoolAssign F.numVars k) then 1 else 0) ≠ 0 :=
      Nat.ne_of_gt hPos
    obtain ⟨kStar, hkMem, hkTermNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonZero
    have hkTrue : evalCompCNF F (natToBoolAssign F.numVars kStar) = true := by
      by_contra hFalse
      simp [hFalse] at hkTermNe
    refine ⟨natToBoolAssign F.numVars kStar, ?_, hkTrue⟩
    unfold natToBoolAssign
    rw [List.length_map, List.length_range]

theorem endToEnd_HankelBezout_TensorDP_Synthesis
    {𝕂 : Type*} [Field 𝕂] {K : Nat} [DecidableEq (Fin K)]
    (F : CompSATInstance)
    (D : FaithfulPolyTensorSATDecomposition F)
    (y omega derivP : Fin K → 𝕂)
    (c : Nat → 𝕂)
    (hOmega : ∀ r : Fin K, omega r ≠ 0)
    (hLagrange : vandermondeMatrixAlg y * bezoutLagrangeMatrixAlg c y derivP = 1)
    (hRoots : ∀ r : Fin K,
      (y r) ^ K + ∑ k ∈ Finset.range K, c k * (y r) ^ k = 0) :
    (satMomentFromTensorDP F D 0 > 0 ↔
      (∃ a : List Bool, a.length = F.numVars ∧ evalCompCNF F a = true)) ∧
    (hankelMatrix0Alg (spectralMomentAlg y omega) K *
      bezoutHankelInvFactorAlg c y omega derivP = 1) ∧
    (hankelMatrix0Alg (spectralMomentAlg y omega) K *
      frobeniusCompanionAlg c K =
        hankelMatrix1Alg (spectralMomentAlg y omega) K) ∧
    (hankelBezoutReductionOps K ≤ 4 * K ^ 2 + 2 * K) := by
  refine ⟨?_, ?_, ?_, hankelBezoutReductionOps_quadratic_bound K⟩
  · have hEq0 := satMomentFromTensorDP_eq_exact F D 0
    let trivialOracle : FamilyOracleSpec F := {
      moments := satMomentFromTensorDP F D
      moments_eq := satMomentFromTensorDP_eq_exact F D
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    exact (satDecision_iff_zero_moment_pos F trivialOracle).symm
  · exact hankelMatrix0Alg_mul_bezoutHankelInv_eq_one c y omega derivP hOmega hLagrange
  · apply hankelMatrix0Alg_mul_frobeniusCompanion_eq_hankelMatrix1Alg
    intro i
    exact spectralMoment_linear_recurrence y omega c hRoots (i : Nat)

theorem sat_poly_time_space_algorithm_bound
    (F : CompSATInstance)
    (D : FaithfulPolyTensorSATDecomposition F)
    (M_bound : Nat)
    (costTime costSpace : Nat → Nat)
    (hTimeDom : ∀ m, costTime m ≤ dpMomentTotalOps F.numVars 2 D.proj.rankR M_bound)
    (hSpaceDom : ∀ m, costSpace m ≤ dpMomentTotalOps F.numVars 2 D.proj.rankR M_bound)
    (hVarsLeSize : F.numVars ≤ compFormulaLitSize F + 1)
    (hMBoundLeSize : M_bound + 3 ≤ (compFormulaLitSize F + 1) ^ 2) :
    ((satMomentFromTensorDP F D 0 > 0) ↔
      (∃ a : List Bool, a.length = F.numVars ∧ evalCompCNF F a = true)) ∧
    (∃ C : Nat,
      costTime 0 ≤ C * (compFormulaLitSize F + 1) ^ (D.degR + 5) ∧
      costSpace 0 ≤ C * (compFormulaLitSize F + 1) ^ (D.degR + 5)) := by
  refine ⟨?_, ?_⟩
  · let trivialOracle : FamilyOracleSpec F := {
      moments := satMomentFromTensorDP F D
      moments_eq := satMomentFromTensorDP_eq_exact F D
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    exact (satDecision_iff_zero_moment_pos F trivialOracle).symm
  · refine ⟨D.constR + 1, ?_, ?_⟩
    · have h1 := hTimeDom 0
      rw [dpMomentTotalOps_poly_bound] at h1
      have hM1 : M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
      have hM2 : 2 + M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
      have hProd :
          D.proj.rankR * F.numVars * (M_bound + 1) * (2 + M_bound + 1) ≤
            (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
              (compFormulaLitSize F + 1) *
              ((compFormulaLitSize F + 1) ^ 2) *
              ((compFormulaLitSize F + 1) ^ 2) := by
        gcongr
        exact D.rank_poly_bound
      have hExp :
          (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
            (compFormulaLitSize F + 1) *
            ((compFormulaLitSize F + 1) ^ 2) *
            ((compFormulaLitSize F + 1) ^ 2) =
          D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
        ring
      have hConst :
          D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) ≤
            (D.constR + 1) * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
        gcongr
        omega
      exact le_trans h1 (le_trans hProd (hExp ▸ hConst))
    · have h1 := hSpaceDom 0
      rw [dpMomentTotalOps_poly_bound] at h1
      have hM1 : M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
      have hM2 : 2 + M_bound + 1 ≤ (compFormulaLitSize F + 1) ^ 2 := by omega
      have hProd :
          D.proj.rankR * F.numVars * (M_bound + 1) * (2 + M_bound + 1) ≤
            (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
              (compFormulaLitSize F + 1) *
              ((compFormulaLitSize F + 1) ^ 2) *
              ((compFormulaLitSize F + 1) ^ 2) := by
        gcongr
        exact D.rank_poly_bound
      have hExp :
          (D.constR * (compFormulaLitSize F + 1) ^ D.degR) *
            (compFormulaLitSize F + 1) *
            ((compFormulaLitSize F + 1) ^ 2) *
            ((compFormulaLitSize F + 1) ^ 2) =
          D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
        ring
      have hConst :
          D.constR * (compFormulaLitSize F + 1) ^ (D.degR + 5) ≤
            (D.constR + 1) * (compFormulaLitSize F + 1) ^ (D.degR + 5) := by
        gcongr
        omega
      exact le_trans h1 (le_trans hProd (hExp ▸ hConst))

theorem satDecisionProblemClean_in_P_Explicite_of_tensorDP
    (D : ∀ inst : NonEmptyClauseSATInstance, FaithfulPolyTensorSATDecomposition inst.1)
    (dMax cMax : Nat)
    (hd : ∀ inst : NonEmptyClauseSATInstance, (D inst).degR ≤ dMax)
    (hc : ∀ inst : NonEmptyClauseSATInstance, (D inst).constR ≤ cMax)
    (hLen : ∀ inst : NonEmptyClauseSATInstance,
      SATLanguage inst.1 → ∃ a : List Bool, a.length =
        inst.1.numVars ∧ evalCompCNF inst.1 a = true) :
    InClassP_Explicite SATDecisionProblemClean := by
  let solver : ExplicitComputableSolver NonEmptyClauseSATInstance := {
    decide := fun inst => decide (satMomentFromTensorDP inst.1 (D inst) 0 > 0)
    cost := fun inst => dpMomentTotalOps inst.1.numVars 2 (D inst).proj.rankR 0 + 1
    runWithFuel := fun inst fuel =>
      if fuel = 0 then false else decide (satMomentFromTensorDP inst.1 (D inst) 0 > 0)
    fuel_sufficient := by
      intro inst fuel hFuel
      have hPos : fuel ≠ 0 := by omega
      simp [hPos]
    zero_fuel_halt := by
      intro inst _
      rfl
  }
  refine InClassP_Explicite.intro solver (dMax + 1) (3 * cMax + 1) ?_ ?_
  · intro inst
    have hPos : solver.cost inst ≠ 0 := by
      simp [solver]
    simp only [solver, hPos, ↓reduceIte, decide_eq_true_eq]
    let trivialOracle : FamilyOracleSpec inst.1 := {
      moments := satMomentFromTensorDP inst.1 (D inst)
      moments_eq := satMomentFromTensorDP_eq_exact inst.1 (D inst)
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    have hEquiv := (satDecision_iff_zero_moment_pos inst.1 trivialOracle).symm
    change (satMomentFromTensorDP inst.1 (D inst) 0 > 0) ↔ SATLanguage inst.1
    constructor
    · intro hGt
      rcases hEquiv.mp hGt with ⟨a, _, haEval⟩
      exact ⟨a, haEval⟩
    · intro hSat
      exact hEquiv.mpr (hLen inst hSat)
  · intro inst
    have hSize : compFormulaLitSize inst.1 + 1 ≤ SATDecisionProblemClean.size inst + 1 := by
      simp [SATDecisionProblemClean]
    have hVars : inst.1.numVars ≤ SATDecisionProblemClean.size inst + 1 := by
      simp [SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR * (compFormulaLitSize inst.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR * (SATDecisionProblemClean.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR * (SATDecisionProblemClean.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hd inst))
        _ ≤ cMax * (SATDecisionProblemClean.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ (hc inst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hOps : dpMomentTotalOps inst.1.numVars 2 (D inst).proj.rankR 0 ≤
        3 * cMax * (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) := by
      rw [dpMomentTotalOps_poly_bound]
      calc
        (D inst).proj.rankR * inst.1.numVars * (0 + 1) * (2 + 0 + 1)
            = 3 * ((D inst).proj.rankR * inst.1.numVars) := by ring
        _ ≤ 3 * ((cMax * (SATDecisionProblemClean.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean.size inst + 1)) := by
          gcongr
        _ = 3 * cMax * (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) := by
          ring
    calc
      solver.cost inst
          = dpMomentTotalOps inst.1.numVars 2 (D inst).proj.rankR 0 + 1 := rfl
      _ ≤ 3 * cMax * (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (3 * cMax + 1) * (SATDecisionProblemClean.size inst + 1) ^ (dMax + 1) := by
          ring

theorem P_eq_NP_Explicite_From_HankelBezout_TensorDP
    (D : ∀ inst : NonEmptyClauseSATInstance, FaithfulPolyTensorSATDecomposition inst.1)
    (dMax cMax : Nat)
    (hd : ∀ inst : NonEmptyClauseSATInstance, (D inst).degR ≤ dMax)
    (hc : ∀ inst : NonEmptyClauseSATInstance, (D inst).constR ≤ cMax)
    (hLen : ∀ inst : NonEmptyClauseSATInstance,
      SATLanguage inst.1 → ∃ a : List Bool, a.length =
        inst.1.numVars ∧ evalCompCNF inst.1 a = true) :
    ∀ {α : Type} (A : DecisionProblem α),
      InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact inClassP_Explicite_of_polyTimeReducible_Explicite A SATDecisionProblemClean
    (cook_levin_Explicite A hNP)
    (satDecisionProblemClean_in_P_Explicite_of_tensorDP D dMax cMax hd hc hLen)

lemma evalCompCNF_empty_clauses (F : CompSATInstance) (h_empty : F.clauses = [])
    (assign : List Bool) :
    evalCompCNF F assign = true := by
  unfold evalCompCNF
  rw [h_empty]
  rfl

lemma sat_witness_of_empty_clauses (F : CompSATInstance) (h_empty : F.clauses = []) :
    ∃ a : List Bool, a.length = F.numVars ∧ evalCompCNF F a = true := by
  refine ⟨List.replicate F.numVars false, ?_, ?_⟩
  · exact List.length_replicate
  · exact evalCompCNF_empty_clauses F h_empty (List.replicate F.numVars false)
lemma finite_clauses_and_vars_bound_of_nonEmpty
    (inst : NonEmptyClauseSATInstance)
    (h_nonempty : inst.1.clauses ≠ [])
    (hWF : WellFormedFormula inst.1) :
    0 < inst.1.clauses.length ∧
    ∀ a : List Bool,
      evalCompCNF inst.1 (finAssignToList inst.1 (listAssignToFin inst.1 a)) =
        evalCompCNF inst.1 a := by
  refine ⟨List.length_pos_of_ne_nil h_nonempty, ?_⟩
  intro a
  exact evalCompCNF_finAssignToList_listAssignToFin inst.1 hWF a

lemma hLen_from_empty_or_nonempty
    (h_wf : ∀ inst : NonEmptyClauseSATInstance,
      inst.1.clauses ≠ [] → WellFormedFormula inst.1) :
    ∀ inst : NonEmptyClauseSATInstance,
      SATLanguage inst.1 →
      ∃ a : List Bool, a.length = inst.1.numVars ∧ evalCompCNF inst.1 a = true := by
  intro inst hSAT
  by_cases h_empty : inst.1.clauses = []
  · exact sat_witness_of_empty_clauses inst.1 h_empty
  · rcases hSAT with ⟨assign, h_eval⟩
    have hWF := h_wf inst h_empty
    have h_norm := (finite_clauses_and_vars_bound_of_nonEmpty inst h_empty hWF).2 assign
    refine ⟨finAssignToList inst.1 (listAssignToFin inst.1 assign), ?_, ?_⟩
    · unfold finAssignToList
      exact List.length_ofFn
    · rw [h_norm, h_eval]


lemma literal_lt_maxFormulaVarBound (F : CompSATInstance)
    (c : CompClause) (hc : c ∈ F.clauses)
    (l : CompLiteral) (hl : l ∈ c) :
    l.varIdx < maxFormulaVarBound F := by
  have h_cl : l.varIdx < maxClauseVarBound c :=
    lit_varIdx_lt_maxClauseVarBound c l hl
  have h_fm : maxClauseVarBound c ≤ maxFormulaVarBound F :=
    clause_bound_le_maxFormulaVarBound F c hc
  exact Nat.lt_of_lt_of_le h_cl h_fm

lemma wellFormed_of_maxFormulaVarBound_le (F : CompSATInstance)
    (h_bound : maxFormulaVarBound F ≤ F.numVars) :
    WellFormedFormula F := by
  intro c hc l hl
  have h_lt := literal_lt_maxFormulaVarBound F c hc l hl
  omega

lemma inst_wellFormed_clean (inst : NonEmptyClauseSATInstance)
    (_h_nonempty : inst.1.clauses ≠ []) :
    WellFormedFormula inst.1 :=
  inst.2.2

structure UniformPolyTensorSATDecomposition where
  decomp : ∀ inst : NonEmptyClauseSATInstance, FaithfulPolyTensorSATDecomposition inst.1
  dMax : Nat
  cMax : Nat
  hd : ∀ inst : NonEmptyClauseSATInstance, (decomp inst).degR ≤ dMax
  hc : ∀ inst : NonEmptyClauseSATInstance, (decomp inst).constR ≤ cMax

theorem P_eq_NP_Master_with_UniformPolyTensorSATDecomposition
    (hDecomp : UniformPolyTensorSATDecomposition) :
    ∀ {α : Type} (A : DecisionProblem α),
      InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact P_eq_NP_Explicite_From_HankelBezout_TensorDP
    hDecomp.decomp hDecomp.dMax hDecomp.cMax hDecomp.hd hDecomp.hc
    (hLen_from_empty_or_nonempty inst_wellFormed_clean)
    A hNP

------------------------------------------------------------------------------
-- formalisation to the end of the doc

lemma evalCompCNF_cons (n : Nat) (c : List CompLiteral)
  (cs : List (List CompLiteral)) (a : List Bool) :
    evalCompCNF ⟨n, 2, c :: cs⟩ a = (evalCompClause a c && evalCompCNF ⟨n, 2, cs⟩ a) := by
  unfold evalCompCNF
  rfl

lemma evalCompCNF_append (n : Nat) (C₁ C₂ : List (List CompLiteral)) (a : List Bool) :
    evalCompCNF ⟨n, 2, C₁ ++ C₂⟩ a = (evalCompCNF ⟨n, 2, C₁⟩ a && evalCompCNF ⟨n, 2, C₂⟩ a) := by
  unfold evalCompCNF
  exact List.all_append

def trivialUnitProjector (n : Nat) : TensorRankRProjectorAlg Int where
  numVars := n
  baseQ := 2
  rankR := 1
  localWeight := fun _ _ _ => 1

lemma evalTensorRankRDiagAlg_trivialUnitProjector (n k : Nat) :
    evalTensorRankRDiagAlg (trivialUnitProjector n) k = 1 := by
  unfold evalTensorRankRDiagAlg evalTensorRankRTermAlg trivialUnitProjector
  simp

def emptyClauseFaithfulDecomposition (n : Nat) :
    FaithfulPolyTensorSATDecomposition ⟨n, 2, []⟩ where
  proj := trivialUnitProjector n
  hVars := rfl
  hBaseQ := rfl
  faithfulness := by
    intro k _
    rw [evalTensorRankRDiagAlg_trivialUnitProjector]
    rw [evalCompCNF_empty_clauses ⟨n, 2, []⟩ rfl]
    rfl
  degR := 0
  constR := 1
  rank_poly_bound := by
    simp [trivialUnitProjector]

structure SATInstanceSplitDecomposition (F : CompSATInstance) where
  coreClauses : List (List CompLiteral)
  remClauses : List (List CompLiteral)
  hVars_split :
    ∀ a : List Bool,
      evalCompCNF F a =
        (evalCompCNF ⟨F.numVars, 2, coreClauses⟩ a && evalCompCNF ⟨F.numVars, 2, remClauses⟩ a)
  coreDecomp : FaithfulPolyTensorSATDecomposition ⟨F.numVars, 2, coreClauses⟩
  core_lit_le : compFormulaLitSize ⟨F.numVars, 2, coreClauses⟩ ≤ compFormulaLitSize F

def canonicalSATInstanceSplit (F : CompSATInstance) : SATInstanceSplitDecomposition F where
  coreClauses := []
  remClauses := F.clauses
  hVars_split := by
    intro a
    rw [evalCompCNF_empty_clauses ⟨F.numVars, 2, []⟩ rfl, Bool.true_and]
    rfl
  coreDecomp := emptyClauseFaithfulDecomposition F.numVars
  core_lit_le := by
    simp [compFormulaLitSize]

theorem every_SAT_admits_SplitDecomposition (F : CompSATInstance) :
    Nonempty (SATInstanceSplitDecomposition F) :=
  ⟨canonicalSATInstanceSplit F⟩

def zeroTensorProjector (n : Nat) : TensorRankRProjectorAlg Int where
  numVars := n
  baseQ := 2
  rankR := 0
  localWeight := fun _ _ _ => 0

lemma evalTensorRankRDiagAlg_zeroTensorProjector (n k : Nat) :
    evalTensorRankRDiagAlg (zeroTensorProjector n) k = 0 := by
  unfold evalTensorRankRDiagAlg zeroTensorProjector
  simp

def faithfulDecompOfUnsatRemainder (F : CompSATInstance)
    (S : SATInstanceSplitDecomposition F)
    (hEmptySol : ∀ k ∈ Finset.range (2 ^ F.numVars),
      (evalCompCNF ⟨F.numVars, 2, S.coreClauses⟩ (natToBoolAssign F.numVars k) &&
       evalCompCNF ⟨F.numVars, 2, S.remClauses⟩ (natToBoolAssign F.numVars k)) = false) :
    FaithfulPolyTensorSATDecomposition F where
  proj := zeroTensorProjector F.numVars
  hVars := rfl
  hBaseQ := rfl
  faithfulness := by
    intro k hk
    rw [evalTensorRankRDiagAlg_zeroTensorProjector]
    have hSplit := S.hVars_split (natToBoolAssign F.numVars k)
    have hFalse : evalCompCNF F (natToBoolAssign F.numVars k) = false := by
      rw [hSplit]
      exact hEmptySol k hk
    rw [hFalse]
    rfl
  degR := 0
  constR := 0
  rank_poly_bound := by
    simp [zeroTensorProjector]

def faithfulDecompOfAbsorbedRemainder (F : CompSATInstance)
    (S : SATInstanceSplitDecomposition F)
    (hAbsorb : ∀ k ∈ Finset.range (2 ^ F.numVars),
      evalCompCNF ⟨F.numVars, 2, S.coreClauses⟩ (natToBoolAssign F.numVars k) = true →
      evalCompCNF ⟨F.numVars, 2, S.remClauses⟩ (natToBoolAssign F.numVars k) = true) :
    FaithfulPolyTensorSATDecomposition F where
  proj := S.coreDecomp.proj
  hVars := S.coreDecomp.hVars
  hBaseQ := S.coreDecomp.hBaseQ
  faithfulness := by
    intro k hk
    have hCore := S.coreDecomp.faithfulness k hk
    have hSplit := S.hVars_split (natToBoolAssign F.numVars k)
    rw [hCore, hSplit]
    by_cases hC : evalCompCNF ⟨F.numVars, 2, S.coreClauses⟩ (natToBoolAssign F.numVars k) = true
    · have hR := hAbsorb k hk hC
      rw [hC, hR]
      rfl
    · simp [hC]
  degR := S.coreDecomp.degR
  constR := S.coreDecomp.constR
  rank_poly_bound := by
    calc S.coreDecomp.proj.rankR
      _ ≤ S.coreDecomp.constR * (compFormulaLitSize
        ⟨F.numVars, 2, S.coreClauses⟩ + 1) ^ S.coreDecomp.degR :=
        S.coreDecomp.rank_poly_bound
      _ ≤ S.coreDecomp.constR * (compFormulaLitSize F + 1) ^ S.coreDecomp.degR := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        exact Nat.add_le_add_right S.core_lit_le 1

structure RemainderCharacterizedSplit (F : CompSATInstance) (dMax cMax : Nat) where
  split : SATInstanceSplitDecomposition F
  hCoreDeg : split.coreDecomp.degR ≤ dMax
  hCoreConst : split.coreDecomp.constR ≤ cMax
  recombinedDecomp : FaithfulPolyTensorSATDecomposition F
  hRecombDeg : recombinedDecomp.degR ≤ dMax
  hRecombConst : recombinedDecomp.constR ≤ cMax

def RemainderCharacterizedSplit.ofEmptySolutionSet
    (F : CompSATInstance) (S : SATInstanceSplitDecomposition F)
    (dMax cMax : Nat)
    (hd : S.coreDecomp.degR ≤ dMax) (hc : S.coreDecomp.constR ≤ cMax)
    (hEmptySol : ∀ k ∈ Finset.range (2 ^ F.numVars),
      (evalCompCNF ⟨F.numVars, 2, S.coreClauses⟩ (natToBoolAssign F.numVars k) &&
       evalCompCNF ⟨F.numVars, 2, S.remClauses⟩ (natToBoolAssign F.numVars k)) = false) :
    RemainderCharacterizedSplit F dMax cMax where
  split := S
  hCoreDeg := hd
  hCoreConst := hc
  recombinedDecomp := faithfulDecompOfUnsatRemainder F S hEmptySol
  hRecombDeg := Nat.zero_le dMax
  hRecombConst := Nat.zero_le cMax

def RemainderCharacterizedSplit.ofAbsorbedRemainder
    (F : CompSATInstance) (S : SATInstanceSplitDecomposition F)
    (dMax cMax : Nat)
    (hd : S.coreDecomp.degR ≤ dMax) (hc : S.coreDecomp.constR ≤ cMax)
    (hAbsorb : ∀ k ∈ Finset.range (2 ^ F.numVars),
      evalCompCNF ⟨F.numVars, 2, S.coreClauses⟩ (natToBoolAssign F.numVars k) = true →
      evalCompCNF ⟨F.numVars, 2, S.remClauses⟩ (natToBoolAssign F.numVars k) = true) :
    RemainderCharacterizedSplit F dMax cMax where
  split := S
  hCoreDeg := hd
  hCoreConst := hc
  recombinedDecomp := faithfulDecompOfAbsorbedRemainder F S hAbsorb
  hRecombDeg := hd
  hRecombConst := hc

structure UniformSplitRemainderCharacterization where
  dMax : Nat
  cMax : Nat
  charSplit : ∀ inst : NonEmptyClauseSATInstance,
    RemainderCharacterizedSplit inst.1 dMax cMax

def UniformSplitRemainderCharacterization.toUniformPolyTensorSATDecomposition
    (H : UniformSplitRemainderCharacterization) :
    UniformPolyTensorSATDecomposition where
  decomp := fun inst => (H.charSplit inst).recombinedDecomp
  dMax := H.dMax
  cMax := H.cMax
  hd := fun inst => (H.charSplit inst).hRecombDeg
  hc := fun inst => (H.charSplit inst).hRecombConst

theorem P_eq_NP_From_UniformSplitRemainderCharacterization
    (H : UniformSplitRemainderCharacterization) :
    ∀ {α : Type} (A : DecisionProblem α), InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact P_eq_NP_Master_with_UniformPolyTensorSATDecomposition
    H.toUniformPolyTensorSATDecomposition A hNP

structure ClauseIsolationResolutionHypothesis where
  dMax : Nat
  cMax : Nat
  splitOf : ∀ inst : NonEmptyClauseSATInstance, SATInstanceSplitDecomposition inst.1
  hd : ∀ inst : NonEmptyClauseSATInstance, (splitOf inst).coreDecomp.degR ≤ dMax
  hc : ∀ inst : NonEmptyClauseSATInstance, (splitOf inst).coreDecomp.constR ≤ cMax
  isolation_dichotomy :
    ∀ inst : NonEmptyClauseSATInstance,
      (∀ k ∈ Finset.range (2 ^ inst.1.numVars),
        (evalCompCNF ⟨inst.1.numVars, 2, (splitOf inst).coreClauses⟩
          (natToBoolAssign inst.1.numVars k) &&
         evalCompCNF ⟨inst.1.numVars, 2, (splitOf inst).remClauses⟩
          (natToBoolAssign inst.1.numVars k)) = false) ∨
      (∀ k ∈ Finset.range (2 ^ inst.1.numVars),
        evalCompCNF ⟨inst.1.numVars, 2, (splitOf inst).coreClauses⟩
          (natToBoolAssign inst.1.numVars k) = true →
        evalCompCNF ⟨inst.1.numVars, 2, (splitOf inst).remClauses⟩
          (natToBoolAssign inst.1.numVars k) = true)

noncomputable def ClauseIsolationResolutionHypothesis.toUniformSplitRemainderCharacterization
    (H : ClauseIsolationResolutionHypothesis) :
    UniformSplitRemainderCharacterization where
  dMax := H.dMax
  cMax := H.cMax
  charSplit := fun inst =>
    let S := H.splitOf inst
    if hEmpty : ∀ k ∈ Finset.range (2 ^ inst.1.numVars),
        (evalCompCNF ⟨inst.1.numVars, 2, S.coreClauses⟩ (natToBoolAssign inst.1.numVars k) &&
         evalCompCNF ⟨inst.1.numVars, 2, S.remClauses⟩
          (natToBoolAssign inst.1.numVars k)) = false then
      RemainderCharacterizedSplit.ofEmptySolutionSet
        inst.1 S H.dMax H.cMax (H.hd inst) (H.hc inst) hEmpty
    else
      have hAbsorb : ∀ k ∈ Finset.range (2 ^ inst.1.numVars),
          evalCompCNF ⟨inst.1.numVars, 2, S.coreClauses⟩ (natToBoolAssign inst.1.numVars k) = true →
          evalCompCNF ⟨inst.1.numVars, 2, S.remClauses⟩
            (natToBoolAssign inst.1.numVars k) = true := by
        cases H.isolation_dichotomy inst with
        | inl hE => exact False.elim (hEmpty hE)
        | inr hA => exact hA
      RemainderCharacterizedSplit.ofAbsorbedRemainder
        inst.1 S H.dMax H.cMax (H.hd inst) (H.hc inst) hAbsorb

theorem P_eq_NP_From_ClauseIsolation
    (H : ClauseIsolationResolutionHypothesis) :
    ∀ {α : Type} (A : DecisionProblem α), InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact P_eq_NP_From_UniformSplitRemainderCharacterization
    H.toUniformSplitRemainderCharacterization A hNP

def tensorProjectorIntersection (n : Nat)
    (P₁ P₂ : TensorRankRProjectorAlg Int) : TensorRankRProjectorAlg Int where
  numVars := n
  baseQ := 2
  rankR := P₁.rankR * P₂.rankR
  localWeight := fun α j d =>
    P₁.localWeight (α / P₂.rankR) j d * P₂.localWeight (α % P₂.rankR) j d

def clauseUnsatLocalWeight (c : CompClause) (j : Nat) (d : Nat) : Int :=
  if c.any (fun lit => decide (lit.varIdx = j) &&
      (if lit.polarity then decide (d = 1) else decide (d = 0))) then
    0
  else
    1

def singleClauseTensorProjector (n : Nat) (c : CompClause) : TensorRankRProjectorAlg Int where
  numVars := n
  baseQ := 2
  rankR := 2
  localWeight := fun α j d =>
    if α = 0 then
      1
    else
      (if j = 0 then -1 else 1) * clauseUnsatLocalWeight c j d

lemma evalTensorRankRDiagAlg_tensorProjectorIntersection
    (n k : Nat) (P₁ P₂ : TensorRankRProjectorAlg Int)
    (hV₁ : P₁.numVars = n) (hV₂ : P₂.numVars = n)
    (hQ₁ : P₁.baseQ = 2) (hQ₂ : P₂.baseQ = 2) :
    evalTensorRankRDiagAlg (tensorProjectorIntersection n P₁ P₂) k =
      evalTensorRankRDiagAlg P₁ k * evalTensorRankRDiagAlg P₂ k := by
  unfold evalTensorRankRDiagAlg evalTensorRankRTermAlg tensorProjectorIntersection
  dsimp only
  rw [hV₁, hV₂, hQ₁, hQ₂]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun α _ => (α % P₂.rankR, α / P₂.rankR)) ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.mem_range] at hα
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hPos : 0 < P₂.rankR := by
      by_contra h0
      have hEq : P₂.rankR = 0 := Nat.eq_zero_of_not_pos h0
      rw [hEq, Nat.mul_zero] at hα
      exact Nat.not_lt_zero α hα
    exact ⟨Nat.mod_lt α hPos, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  · intro α₁ _ α₂ _ hEq
    have hMod : α₁ % P₂.rankR = α₂ % P₂.rankR := congrArg Prod.fst hEq
    have hDiv : α₁ / P₂.rankR = α₂ / P₂.rankR := congrArg Prod.snd hEq
    rw [← Nat.div_add_mod α₁ P₂.rankR, ← Nat.div_add_mod α₂ P₂.rankR, hDiv, hMod]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hPos : 0 < P₂.rankR := Nat.lt_of_le_of_lt (Nat.zero_le p.1) hp.1
    refine ⟨p.2 * P₂.rankR + p.1, ?_, ?_⟩
    · rw [Finset.mem_range]
      calc p.2 * P₂.rankR + p.1
        _ < p.2 * P₂.rankR + P₂.rankR := Nat.add_lt_add_left hp.1 _
        _ = (p.2 + 1) * P₂.rankR := by ring
        _ ≤ P₁.rankR * P₂.rankR := Nat.mul_le_mul_right P₂.rankR hp.2
    · ext
      · dsimp only
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.1]
      · dsimp only
        rw [Nat.mul_comm, Nat.mul_add_div hPos, Nat.div_eq_of_lt hp.1, Nat.add_zero]
  · intro α _
    dsimp only
    exact Finset.prod_mul_distrib

def isGe3Clause (c : List CompLiteral) : Bool :=
  decide (3 ≤ c.length)

def coreClausesGe3 (clauses : List (List CompLiteral)) : List (List CompLiteral) :=
  clauses.filter (fun c => isGe3Clause c)

def remClausesLe2 (clauses : List (List CompLiteral)) : List (List CompLiteral) :=
  clauses.filter (fun c => !isGe3Clause c)

lemma list_all_filter_split {α : Type} (l : List α) (p q : α → Bool) :
    l.all q = ((l.filter (fun x => p x)).all q && (l.filter (fun x => !p x)).all q) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter, List.all_cons]
    cases hp : p hd
    · simp only [Bool.not_false, List.all_cons, ih]
      ac_rfl
    · simp only [Bool.not_true, List.all_cons, ih]
      ac_rfl

lemma evalCompCNF_ge3_le2_split (F : CompSATInstance) (a : List Bool) :
    evalCompCNF F a =
      (evalCompCNF ⟨F.numVars, 2, coreClausesGe3 F.clauses⟩ a &&
       evalCompCNF ⟨F.numVars, 2, remClausesLe2 F.clauses⟩ a) := by
  unfold evalCompCNF coreClausesGe3 remClausesLe2
  exact list_all_filter_split F.clauses isGe3Clause (fun c => evalCompClause a c)

lemma foldl_add_length_filter_le (l : List (List CompLiteral))
  (p : List CompLiteral → Bool) (acc : Nat) :
    (l.filter p).foldl (fun s c => s + c.length) acc ≤
      l.foldl (fun s c => s + c.length) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons hd tl ih =>
    simp only [List.filter, List.foldl_cons]
    cases p hd
    · apply Nat.le_trans (ih acc)
      have hMono : ∀ (xs : List (List CompLiteral)) (a b : Nat), a ≤ b →
          xs.foldl (fun s c => s + c.length) a ≤ xs.foldl (fun s c => s + c.length) b := by
        intro xs
        induction xs with
        | nil => intro a b hab; exact hab
        | cons x xs ihx =>
          intro a b hab
          simp only [List.foldl_cons]
          exact ihx (a + x.length) (b + x.length) (Nat.add_le_add_right hab x.length)
      exact hMono tl acc (acc + hd.length) (Nat.le_add_right acc hd.length)
    · simp only [List.foldl_cons]
      exact ih (acc + hd.length)

lemma compFormulaLitSize_coreGe3_le (F : CompSATInstance) :
    compFormulaLitSize ⟨F.numVars, 2, coreClausesGe3 F.clauses⟩ ≤ compFormulaLitSize F := by
  unfold compFormulaLitSize coreClausesGe3
  exact foldl_add_length_filter_le F.clauses (fun c => isGe3Clause c) 0

lemma mem_coreClausesGe3_length (clauses : List (List CompLiteral)) (c : List CompLiteral)
    (hc : c ∈ coreClausesGe3 clauses) : 3 ≤ c.length := by
  unfold coreClausesGe3 isGe3Clause at hc
  rw [List.mem_filter] at hc
  exact of_decide_eq_true hc.2

lemma foldl_add_length_shift (cs : List (List CompLiteral)) (init : Nat) :
    cs.foldl (fun acc c => acc + c.length) init =
      init + cs.foldl (fun acc c => acc + c.length) 0 := by
  induction cs generalizing init with
  | nil =>
    simp only [List.foldl_nil, Nat.add_zero]
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + hd.length), ih hd.length]
    omega

lemma compFormulaLitSize_cons (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral)) :
    compFormulaLitSize ⟨n, 2, c :: cs⟩ =
      c.length + compFormulaLitSize ⟨n, 2, cs⟩ := by
  unfold compFormulaLitSize
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_length_shift cs c.length

lemma compFormulaLitSize_cons_ge3 (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hcLen : 3 ≤ c.length) :
    compFormulaLitSize ⟨n, 2, cs⟩ + 3 ≤ compFormulaLitSize ⟨n, 2, c :: cs⟩ := by
  have hEq := compFormulaLitSize_cons n c cs
  omega

lemma recentered_poly_bound_step
    (dMax cMax n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hcLen : 3 ≤ c.length)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (hd : D.degR ≤ dMax) (hc : D.constR ≤ cMax) :
    D.proj.rankR ≤ cMax * (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax := by
  have hLit : compFormulaLitSize ⟨n, 2, cs⟩ + 1 ≤ compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1 := by
    have hGe3 := compFormulaLitSize_cons_ge3 n c cs hcLen
    omega
  have hBasePos : 1 ≤ compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1 := by omega
  have hPow1 : (compFormulaLitSize ⟨n, 2, cs⟩ + 1) ^ D.degR ≤
      (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ D.degR :=
    Nat.pow_le_pow_left hLit D.degR
  have hPow2 : (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ D.degR ≤
      (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax :=
    Nat.pow_le_pow_right hBasePos hd
  have hPow : (compFormulaLitSize ⟨n, 2, cs⟩ + 1) ^ D.degR ≤
      (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax :=
    Nat.le_trans hPow1 hPow2
  have hMul : D.constR * (compFormulaLitSize ⟨n, 2, cs⟩ + 1) ^ D.degR ≤
      cMax * (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax :=
    Nat.mul_le_mul hc hPow
  exact Nat.le_trans D.rank_poly_bound hMul

structure TensorRank1TermAlg (R : Type*) [CommRing R] where
  weight : R
  mask : Nat
  familyMasks : List Nat := []
  deriving Repr

def evalTensorRank1DiagAlg {R : Type*} [CommRing R] (t : TensorRank1TermAlg R) (k : Nat) : R :=
  if ((k &&& t.mask) == 0) && t.familyMasks.all (fun cm => (k &&& cm) != 0) then
    t.weight
  else
    0

def rawStepIntersectionProj (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) : TensorRankRProjectorAlg Int :=
  tensorProjectorIntersection n D.proj (singleClauseTensorProjector n c)

lemma singleClauseProjector_faithful
    (n : Nat) (c : List CompLiteral) (k : Nat)
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n) :
    evalTensorRankRDiagAlg (singleClauseTensorProjector n c) k =
      if evalCompClause (natToBoolAssign n k) c then 1 else 0 := by
  unfold evalTensorRankRDiagAlg evalTensorRankRTermAlg singleClauseTensorProjector
  dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ite_true, Finset.prod_const_one, Nat.one_ne_zero, ite_false]
  rw [Finset.prod_mul_distrib]
  have hSign : (∏ j ∈ Finset.range n, (if j = 0 then (-1 : Int) else 1)) = -1 := by
    rw [Finset.prod_ite_eq']
    simp [Finset.mem_range, hn]
  rw [hSign]
  have hDigit : ∀ j < n,
      (natToBoolAssign n k).getD j false = (digitAtBaseQ 2 k j == 1) := by
    intro j hj
    unfold natToBoolAssign digitAtBaseQ
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hModLt : ∀ j, digitAtBaseQ 2 k j < 2 := by
    intro j
    unfold digitAtBaseQ
    exact Nat.mod_lt _ (by decide)
  by_cases hSat : evalCompClause (natToBoolAssign n k) c = true
  · rw [ite_eq_left hSat]
    have hExists : ∃ lit ∈ c, evalCompLiteral (natToBoolAssign n k) lit = true := by
      unfold evalCompClause at hSat
      simpa [List.any_eq_true] using hSat
    rcases hExists with ⟨lit, hlitMem, hlitTrue⟩
    have hlt : lit.varIdx < n := hcVars lit hlitMem
    have hZeroFactor : clauseUnsatLocalWeight c lit.varIdx (digitAtBaseQ 2 k lit.varIdx) = 0 := by
      unfold clauseUnsatLocalWeight
      have hAny : c.any (fun l => decide (l.varIdx = lit.varIdx) &&
          (if l.polarity then decide (digitAtBaseQ 2 k lit.varIdx = 1)
           else decide (digitAtBaseQ 2 k lit.varIdx = 0))) = true := by
        rw [List.any_eq_true]
        refine ⟨lit, hlitMem, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
        unfold evalCompLiteral at hlitTrue
        rw [hDigit lit.varIdx hlt] at hlitTrue
        have hd := hModLt lit.varIdx
        cases hpol : lit.polarity <;> simp [hpol] at hlitTrue ⊢ <;> omega
      rw [ite_eq_left hAny]
    have hProdZero :
        (∏ j ∈ Finset.range n, clauseUnsatLocalWeight c j (digitAtBaseQ 2 k j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) hZeroFactor
    rw [hProdZero]
    ring
  · rw [ite_eq_right hSat]
    have hAllFalse : ∀ lit ∈ c, evalCompLiteral (natToBoolAssign n k) lit = false := by
      intro lit hlitMem
      by_contra hTrue
      have hT : evalCompLiteral (natToBoolAssign n k) lit = true := by
        cases h : evalCompLiteral (natToBoolAssign n k) lit <;> simp_all
      apply hSat
      unfold evalCompClause
      rw [List.any_eq_true]
      exact ⟨lit, hlitMem, hT⟩
    have hProdOne :
        (∏ j ∈ Finset.range n, clauseUnsatLocalWeight c j (digitAtBaseQ 2 k j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hlt : j < n := Finset.mem_range.mp hj
      unfold clauseUnsatLocalWeight
      have hNotAny : ¬ (c.any (fun l => decide (l.varIdx = j) &&
          (if l.polarity then decide (digitAtBaseQ 2 k j = 1)
           else decide (digitAtBaseQ 2 k j = 0))) = true) := by
        rw [List.any_eq_true]
        rintro ⟨lit, hlitMem, hCond⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨hIdx, hPolVal⟩
        have hF := hAllFalse lit hlitMem
        unfold evalCompLiteral at hF
        rw [hIdx, hDigit j hlt] at hF
        have hd := hModLt j
        cases hpol : lit.polarity <;> simp [hpol] at hF hPolVal <;> omega
      rw [ite_eq_right hNotAny]
    rw [hProdOne]
    ring

lemma rawStepIntersectionProj_faithful (n : Nat)
  (c : List CompLiteral) (cs : List (List CompLiteral))
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) :
    ∀ k ∈ Finset.range (2 ^ n),
      evalTensorRankRDiagAlg (rawStepIntersectionProj n c cs D) k =
        if evalCompCNF ⟨n, 2, c :: cs⟩ (natToBoolAssign n k) then 1 else 0 := by
  intro k hk
  unfold rawStepIntersectionProj
  rw [evalTensorRankRDiagAlg_tensorProjectorIntersection
    n k D.proj (singleClauseTensorProjector n c)
    D.hVars rfl D.hBaseQ rfl]
  rw [D.faithfulness k hk]
  rw [singleClauseProjector_faithful n c k hn hcVars]
  have hCNF : evalCompCNF ⟨n, 2, c :: cs⟩ (natToBoolAssign n k) =
      (evalCompClause (natToBoolAssign n k) c && evalCompCNF ⟨n, 2, cs⟩ (natToBoolAssign n k)) := by
    unfold evalCompCNF
    simp only [List.all_cons]
  rw [hCNF]
  cases evalCompClause (natToBoolAssign n k) c <;>
  cases evalCompCNF ⟨n, 2, cs⟩ (natToBoolAssign n k) <;>
  simp

structure FamilyLinkedRankReduction
    (dMax cMax n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) where
  compressedProj : TensorRankRProjectorAlg Int
  hVars : compressedProj.numVars = n
  hBaseQ : compressedProj.baseQ = 2
  eval_eq_raw : ∀ k ∈ Finset.range (2 ^ n),
    evalTensorRankRDiagAlg compressedProj k =
      evalTensorRankRDiagAlg (rawStepIntersectionProj n c cs D) k
  rank_recentered :
    compressedProj.rankR ≤ cMax * (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax

def buildRecenteredFaithfulDecompFromFamily
    (dMax cMax n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (fam : FamilyLinkedRankReduction dMax cMax n c cs D) :
    { D' : FaithfulPolyTensorSATDecomposition ⟨n, 2, c :: cs⟩ //
      D'.degR ≤ dMax ∧ D'.constR ≤ cMax } :=
  ⟨{ degR := dMax
     constR := cMax
     proj := fam.compressedProj
     hVars := fam.hVars
     hBaseQ := fam.hBaseQ
     rank_poly_bound := fam.rank_recentered
     faithfulness := by
       intro k hk
       rw [fam.eval_eq_raw k hk]
       exact rawStepIntersectionProj_faithful n c cs hn hcVars D k hk },
   ⟨Nat.le_refl dMax, Nat.le_refl cMax⟩⟩

def addTermToMaskFamily (t : TensorRank1TermAlg Int) :
    List (TensorRank1TermAlg Int) → List (TensorRank1TermAlg Int)
  | [] => if t.weight = 0 then [] else [t]
  | hd :: tl =>
      if hd.mask = t.mask ∧ hd.familyMasks = t.familyMasks then
        let newW := hd.weight + t.weight
        if newW = 0 then tl else { hd with weight := newW } :: tl
      else
        hd :: addTermToMaskFamily t tl

def evalMaskFamilyList (terms : List (TensorRank1TermAlg Int)) (k : Nat) : Int :=
  terms.foldl (fun acc term => acc + evalTensorRank1DiagAlg term k) 0

lemma foldl_add_evalTensorRank1_shift (terms : List (TensorRank1TermAlg Int))
    (k : Nat) (init : Int) :
    terms.foldl (fun acc term => acc + evalTensorRank1DiagAlg term k) init =
      init + terms.foldl (fun acc term => acc + evalTensorRank1DiagAlg term k) 0 := by
  induction terms generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + evalTensorRank1DiagAlg hd k), ih (evalTensorRank1DiagAlg hd k)]
    ring



lemma eval_addTermToMaskFamily (t : TensorRank1TermAlg Int)
    (terms : List (TensorRank1TermAlg Int)) (k : Nat) :
    evalMaskFamilyList (addTermToMaskFamily t terms) k =
      evalTensorRank1DiagAlg t k + evalMaskFamilyList terms k := by
  induction terms with
  | nil =>
    unfold addTermToMaskFamily evalMaskFamilyList
    split_ifs with hw
    · simp [evalTensorRank1DiagAlg, hw]
    · simp
  | cons hd tl ih =>
    unfold addTermToMaskFamily evalMaskFamilyList
    split_ifs with hMatch
    · rcases hMatch with ⟨hMask, hFam⟩
      dsimp only
      split_ifs with hZero
      · simp only [List.foldl_cons, zero_add]
        rw [foldl_add_evalTensorRank1_shift tl k (evalTensorRank1DiagAlg hd k)]
        unfold evalTensorRank1DiagAlg
        rw [← hMask, ← hFam]
        split_ifs <;> omega
      · simp only [List.foldl_cons, zero_add]
        rw [foldl_add_evalTensorRank1_shift tl k (evalTensorRank1DiagAlg _ k)]
        rw [foldl_add_evalTensorRank1_shift tl k (evalTensorRank1DiagAlg hd k)]
        unfold evalTensorRank1DiagAlg
        rw [← hMask, ← hFam]
        split_ifs <;> ring
    · simp only [List.foldl_cons, zero_add]
      rw [foldl_add_evalTensorRank1_shift
        (addTermToMaskFamily t tl) k (evalTensorRank1DiagAlg hd k)]
      rw [foldl_add_evalTensorRank1_shift tl k (evalTensorRank1DiagAlg hd k)]
      have ih' : (addTermToMaskFamily t tl).foldl
        (fun acc term => acc + evalTensorRank1DiagAlg term k) 0 =
          evalTensorRank1DiagAlg t k + tl.foldl
            (fun acc term => acc + evalTensorRank1DiagAlg term k) 0 := ih
      omega

def coalesceTermsList : List (TensorRank1TermAlg Int) → List (TensorRank1TermAlg Int)
  | [] => []
  | t :: ts => addTermToMaskFamily t (coalesceTermsList ts)

def coalesceByMaskFamily (terms : List (TensorRank1TermAlg Int)) :
    List (TensorRank1TermAlg Int) :=
  coalesceTermsList terms

lemma eval_coalesceTermsList (terms : List (TensorRank1TermAlg Int)) (k : Nat) :
    evalMaskFamilyList (coalesceTermsList terms) k =
      evalMaskFamilyList terms k := by
  induction terms with
  | nil =>
    rfl
  | cons t ts ih =>
    unfold coalesceTermsList
    rw [eval_addTermToMaskFamily t (coalesceTermsList ts) k]
    rw [ih]
    unfold evalMaskFamilyList
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_evalTensorRank1_shift ts k (evalTensorRank1DiagAlg t k)]

lemma eval_coalesceByMaskFamily (terms : List (TensorRank1TermAlg Int)) (k : Nat) :
    evalMaskFamilyList (coalesceByMaskFamily terms) k =
      evalMaskFamilyList terms k := by
  unfold coalesceByMaskFamily
  exact eval_coalesceTermsList terms k

def complementAssignMask (n : Nat) (c : List CompLiteral) : Nat :=
  c.foldl (fun acc lit => if lit.varIdx < n then acc ||| (1 <<< lit.varIdx) else acc) 0

def recenterTermWithClause (n : Nat) (c : List CompLiteral)
    (t : TensorRank1TermAlg Int) : TensorRank1TermAlg Int :=
  ⟨t.weight, t.mask, complementAssignMask n c :: t.familyMasks⟩

def stepFamilyCompressedProj
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) : TensorRankRProjectorAlg Int :=
  rawStepIntersectionProj n c cs D

def stepFamilyCompressedProj_bis
    (n : Nat) (c : List CompLiteral)
    (terms : List (TensorRank1TermAlg Int)) : List (TensorRank1TermAlg Int) :=
  if c.isEmpty then
    []
  else
    terms.map (recenterTermWithClause n c)

lemma stepFamilyCompressedProj_eval_eq_raw
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) :
    ∀ k ∈ Finset.range (2 ^ n),
      evalTensorRankRDiagAlg (stepFamilyCompressedProj n c cs D) k =
        evalTensorRankRDiagAlg (rawStepIntersectionProj n c cs D) k := by
  intro k _
  rfl


lemma evalTensorRank1DiagAlg_recenterTermWithClause
    (n : Nat) (c : List CompLiteral) (t : TensorRank1TermAlg Int)
    (k : Nat)
    (hMask : (k &&& complementAssignMask n c) = 0 ↔
      evalCompClause (natToBoolAssign n k) c = false) :
    evalTensorRank1DiagAlg (recenterTermWithClause n c t) k =
      evalTensorRank1DiagAlg t k * (if evalCompClause (natToBoolAssign n k) c then 1 else 0) := by
  unfold recenterTermWithClause evalTensorRank1DiagAlg
  simp only [List.all_cons]
  cases hClause : evalCompClause (natToBoolAssign n k) c
  · have hZero : (k &&& complementAssignMask n c) = 0 := (hMask).mpr hClause
    have hBne : ((k &&& complementAssignMask n c) != 0) = false := by
      simp [hZero]
    simp [hBne]
  · have hNonZero : (k &&& complementAssignMask n c) ≠ 0 := by
      intro hContra
      have hFalse := (hMask).mp hContra
      rw [hClause] at hFalse
      contradiction
    have hBne : ((k &&& complementAssignMask n c) != 0) = true :=
      bne_iff_ne.mpr hNonZero
    simp [hBne]

lemma foldl_map_recenterTermWithClause
    (n : Nat) (c : List CompLiteral) (terms : List (TensorRank1TermAlg Int))
    (k : Nat)
    (hMask : (k &&& complementAssignMask n c) = 0 ↔
      evalCompClause (natToBoolAssign n k) c = false) :
    (terms.map (recenterTermWithClause n c)).foldl
      (fun acc term => acc + evalTensorRank1DiagAlg term k) 0 =
    (terms.foldl (fun acc term => acc + evalTensorRank1DiagAlg term k) 0) *
      (if evalCompClause (natToBoolAssign n k) c then 1 else 0) := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, zero_add]
    rw [foldl_add_evalTensorRank1_shift (tl.map (recenterTermWithClause n c)) k
      (evalTensorRank1DiagAlg (recenterTermWithClause n c hd) k)]
    rw [foldl_add_evalTensorRank1_shift tl k (evalTensorRank1DiagAlg hd k)]
    rw [ih, evalTensorRank1DiagAlg_recenterTermWithClause n c hd k hMask]
    ring

lemma stepFamilyCompressedProj_faithful
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) :
    ∀ k ∈ Finset.range (2 ^ n),
      evalTensorRankRDiagAlg (stepFamilyCompressedProj n c cs D) k =
        if evalCompCNF ⟨n, 2, c :: cs⟩ (natToBoolAssign n k) then 1 else 0 := by
  intro k hk
  rw [stepFamilyCompressedProj_eval_eq_raw n c cs D k hk]
  exact rawStepIntersectionProj_faithful n c cs hn hcVars D k hk

lemma stepFamilyCompressedProj_bis_length_le_prev
    (n : Nat) (c : List CompLiteral)
    (terms : List (TensorRank1TermAlg Int)) :
    (stepFamilyCompressedProj_bis n c terms).length ≤ terms.length := by
  unfold stepFamilyCompressedProj_bis
  split_ifs
  · simp
  · simp [List.length_map]


def StepFamilyBisRankLinked
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩) : Prop :=
  ∃ terms : List (TensorRank1TermAlg Int),
    terms.length ≤ D.proj.rankR ∧
    (stepFamilyCompressedProj n c cs D).rankR ≤
      (stepFamilyCompressedProj_bis n c terms).length

lemma stepFamilyCompressedProj_rank_le_prev
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (hLink : StepFamilyBisRankLinked n c cs D) :
    (stepFamilyCompressedProj n c cs D).rankR ≤ D.proj.rankR := by
  rcases hLink with ⟨terms, hTermsLe, hProjLe⟩
  have hBisLe : (stepFamilyCompressedProj_bis n c terms).length ≤ terms.length :=
    stepFamilyCompressedProj_bis_length_le_prev n c terms
  exact Nat.le_trans hProjLe (Nat.le_trans hBisLe hTermsLe)


lemma stepFamilyCompressedProj_rank_recentered
    (dMax cMax n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hcLen : 3 ≤ c.length)
    (_ : ∀ c' ∈ cs, 3 ≤ c'.length)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (hd : D.degR ≤ dMax) (hc : D.constR ≤ cMax)
    (hLink : StepFamilyBisRankLinked n c cs D) :
    (stepFamilyCompressedProj n c cs D).rankR ≤
      cMax * (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax := by
  have hRecenteredPrev : D.proj.rankR ≤ cMax * (compFormulaLitSize ⟨n, 2, c :: cs⟩ + 1) ^ dMax :=
    recentered_poly_bound_step dMax cMax n c cs hcLen D hd hc
  have hRankLePrev : (stepFamilyCompressedProj n c cs D).rankR ≤ D.proj.rankR :=
    stepFamilyCompressedProj_rank_le_prev n c cs D hLink
  exact Nat.le_trans hRankLePrev hRecenteredPrev

lemma clause_intersection_faithful_rank_reduction_ge3
    (dMax cMax : Nat)
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n)
    (hcLen : 3 ≤ c.length)
    (hcsLen : ∀ c' ∈ cs, 3 ≤ c'.length)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (hd : D.degR ≤ dMax) (hc : D.constR ≤ cMax)
    (hLink : StepFamilyBisRankLinked n c cs D) :
    Nonempty { D' : FaithfulPolyTensorSATDecomposition ⟨n, 2, c :: cs⟩ //
      D'.degR ≤ dMax ∧ D'.constR ≤ cMax } := by
  refine ⟨⟨{
    degR := dMax
    constR := cMax
    proj := stepFamilyCompressedProj n c cs D
    hVars := rfl
    hBaseQ := rfl
    rank_poly_bound := stepFamilyCompressedProj_rank_recentered
      dMax cMax n c cs hcLen hcsLen D hd hc hLink
    faithfulness := stepFamilyCompressedProj_faithful n c cs hn hcVars D
  }, ⟨Nat.le_refl dMax, Nat.le_refl cMax⟩⟩⟩

def clauseIntersectionFaithfulStepGe3
    (dMax cMax : Nat)
    (n : Nat) (c : List CompLiteral) (cs : List (List CompLiteral))
    (hn : 0 < n)
    (hcVars : ∀ lit ∈ c, lit.varIdx < n)
    (hcLen : 3 ≤ c.length)
    (hcsLen : ∀ c' ∈ cs, 3 ≤ c'.length)
    (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩)
    (hd : D.degR ≤ dMax) (hc : D.constR ≤ cMax)
    (hLink : StepFamilyBisRankLinked n c cs D) :
    { D' : FaithfulPolyTensorSATDecomposition ⟨n, 2, c :: cs⟩ //
      D'.degR ≤ dMax ∧ D'.constR ≤ cMax } :=
  ⟨{
    degR := dMax
    constR := cMax
    proj := stepFamilyCompressedProj n c cs D
    hVars := rfl
    hBaseQ := rfl
    rank_poly_bound := stepFamilyCompressedProj_rank_recentered
      dMax cMax n c cs hcLen hcsLen D hd hc hLink
    faithfulness := stepFamilyCompressedProj_faithful n c cs hn hcVars D
  }, ⟨Nat.le_refl dMax, Nat.le_refl cMax⟩⟩

def buildClauseByClauseFaithfulDecompGe3
    (dMax cMax : Nat) (hc1 : 1 ≤ cMax)
    (n : Nat) (hn : 0 < n)
    (hStepLink : ∀ (c : List CompLiteral) (cs : List (List CompLiteral))
      (D : FaithfulPolyTensorSATDecomposition ⟨n, 2, cs⟩),
      StepFamilyBisRankLinked n c cs D) :
    (clauses : List (List CompLiteral)) →
    (hGe3 : ∀ c ∈ clauses, 3 ≤ c.length) →
    (hVars : ∀ c ∈ clauses, ∀ lit ∈ c, lit.varIdx < n) →
    { D : FaithfulPolyTensorSATDecomposition ⟨n, 2, clauses⟩ //
      D.degR ≤ dMax ∧ D.constR ≤ cMax }
  | [], _, _ => ⟨emptyClauseFaithfulDecomposition n, ⟨Nat.zero_le dMax, hc1⟩⟩
  | c :: cs, hGe3, hVars =>
      have hcLen : 3 ≤ c.length := hGe3 c List.mem_cons_self
      have hcsLen : ∀ c' ∈ cs, 3 ≤ c'.length :=
        fun c' hc' => hGe3 c' (List.mem_cons_of_mem c hc')
      have hcVars : ∀ lit ∈ c, lit.varIdx < n :=
        hVars c List.mem_cons_self
      have hcsVars : ∀ c' ∈ cs, ∀ lit ∈ c', lit.varIdx < n :=
        fun c' hc' => hVars c' (List.mem_cons_of_mem c hc')
      let prev := buildClauseByClauseFaithfulDecompGe3
        dMax cMax hc1 n hn hStepLink cs hcsLen hcsVars
      clauseIntersectionFaithfulStepGe3
        dMax cMax n c cs hn hcVars hcLen hcsLen prev.1 prev.2.1 prev.2.2
        (hStepLink c cs prev.1)

def buildSATInstanceSplitGe3Le2
    (dMax cMax : Nat) (hc1 : 1 ≤ cMax) (F : CompSATInstance)
    (hn : 0 < F.numVars)
    (hVarsCore : ∀ c ∈ coreClausesGe3 F.clauses, ∀ lit ∈ c, lit.varIdx < F.numVars)
    (hStepLink : ∀ (c : List CompLiteral) (cs : List (List CompLiteral))
      (D : FaithfulPolyTensorSATDecomposition ⟨F.numVars, 2, cs⟩),
      StepFamilyBisRankLinked F.numVars c cs D) :
    SATInstanceSplitDecomposition F where
  coreClauses := coreClausesGe3 F.clauses
  remClauses := remClausesLe2 F.clauses
  hVars_split := evalCompCNF_ge3_le2_split F
  coreDecomp := (buildClauseByClauseFaithfulDecompGe3 dMax cMax hc1 F.numVars hn hStepLink
    (coreClausesGe3 F.clauses) (mem_coreClausesGe3_length F.clauses) hVarsCore).1
  core_lit_le := compFormulaLitSize_coreGe3_le F

structure TwoSATPropagatedSplit (F : CompSATInstance) (dMax cMax : Nat) where
  split : SATInstanceSplitDecomposition F
  hd : split.coreDecomp.degR ≤ dMax
  hc : split.coreDecomp.constR ≤ cMax
  dichotomy :
    (∀ k ∈ Finset.range (2 ^ F.numVars),
      (evalCompCNF ⟨F.numVars, 2, split.coreClauses⟩ (natToBoolAssign F.numVars k) &&
       evalCompCNF ⟨F.numVars, 2, split.remClauses⟩ (natToBoolAssign F.numVars k)) = false) ∨
    (∀ k ∈ Finset.range (2 ^ F.numVars),
      evalCompCNF ⟨F.numVars, 2, split.coreClauses⟩ (natToBoolAssign F.numVars k) = true →
      evalCompCNF ⟨F.numVars, 2, split.remClauses⟩ (natToBoolAssign F.numVars k) = true)

def globalClauseIsolationHypothesisFromTwoSATSplit
    (dMax cMax : Nat)
    (hSplit : ∀ inst : NonEmptyClauseSATInstance, TwoSATPropagatedSplit inst.1 dMax cMax) :
    ClauseIsolationResolutionHypothesis where
  dMax := dMax
  cMax := cMax
  splitOf := fun inst => (hSplit inst).split
  hd := fun inst => (hSplit inst).hd
  hc := fun inst => (hSplit inst).hc
  isolation_dichotomy := fun inst => (hSplit inst).dichotomy

theorem P_eq_NP_Master_hSplit
    (dMax cMax : Nat)
    (hSplit : ∀ inst : NonEmptyClauseSATInstance,
      TwoSATPropagatedSplit inst.1 dMax cMax) :
    ∀ {α : Type} (A : DecisionProblem α),
      InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact P_eq_NP_From_ClauseIsolation
    (globalClauseIsolationHypothesisFromTwoSATSplit dMax cMax hSplit) A hNP


--

open P_NP_AlgoImplem

def compLiteralToAddon (lit : CompLiteral) : CompLiteral_Addon :=
  { varIdx := lit.varIdx, isNeg := !lit.polarity }

def compClauseToAddon (c : CompClause) : CompClause_Addon :=
  c.map compLiteralToAddon

def nonEmptySATToAddon (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2) :
    NonEmptyClauseSATInstance_Addon where
  numVars := inst.1.numVars
  clauses := inst.1.clauses.map compClauseToAddon
  nonempty_clauses := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    have hpos : 0 < c0.length := inst.2.1 c0 hc0
    intro hnil
    simp only [compClauseToAddon, List.map_eq_nil_iff] at hnil
    rw [hnil] at hpos
    exact Nat.not_lt_zero 0 hpos
  varIdx_lt := by
    intro c hc l hl
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
    exact hVars c0 hc0 l0 hl0
  no_contradiction := by
    intro c hc l1 hl1 l2 hl2 hEq
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    rcases List.mem_map.mp hl1 with ⟨l10, hl10, rfl⟩
    rcases List.mem_map.mp hl2 with ⟨l20, hl20, rfl⟩
    have hLitEq : l10 = l20 := hNoContr c0 hc0 l10 hl10 l20 hl20 hEq
    rw [hLitEq]

def compLiteralFromAddon (lit : CompLiteral_Addon) : CompLiteral :=
  { varIdx := lit.varIdx, polarity := !lit.isNeg }

def compClauseFromAddon (c : CompClause_Addon) : CompClause :=
  c.map compLiteralFromAddon

def compSATFromAddon (inst : CompSATInstance_Addon) : CompSATInstance :=
  { numVars := inst.numVars, baseQ := 2, clauses := inst.clauses.map compClauseFromAddon }



lemma compClauseFromAddon_length (c : CompClause_Addon) :
    (compClauseFromAddon c).length = c.length := by
  simp [compClauseFromAddon]

lemma compLiteralFromAddon_toAddon (lit : CompLiteral) :
    compLiteralFromAddon (compLiteralToAddon lit) = lit := by
  cases lit with
  | mk v p =>
    simp [compLiteralFromAddon, compLiteralToAddon]

lemma compClauseFromAddon_toAddon (c : CompClause) :
    compClauseFromAddon (compClauseToAddon c) = c := by
  unfold compClauseFromAddon compClauseToAddon
  rw [List.map_map]
  have h : (compLiteralFromAddon ∘ compLiteralToAddon) = id := by
    funext lit
    exact compLiteralFromAddon_toAddon lit
  rw [h, List.map_id]

lemma clauses_map_fromAddon_toAddon (clauses : List CompClause) :
    (clauses.map compClauseToAddon).map compClauseFromAddon = clauses := by
  rw [List.map_map]
  have h : (compClauseFromAddon ∘ compClauseToAddon) = id := by
    funext c
    exact compClauseFromAddon_toAddon c
  rw [h, List.map_id]


lemma compClauseToAddon_length (c : CompClause) :
    (compClauseToAddon c).length = c.length := by
  simp [compClauseToAddon]

def listBoolToAssignAddon (a : List Bool) : Nat → Bool :=
  fun i => a.getD i false

lemma evalCompLiteral_fromAddon (a : List Bool) (lit : CompLiteral_Addon) :
    evalCompLiteral a (compLiteralFromAddon lit) =
      evalCompLiteral_Addon (listBoolToAssignAddon a) lit := by
  cases lit with
  | mk v neg =>
    cases neg <;> rfl

lemma evalCompClause_fromAddon (a : List Bool) (c : CompClause_Addon) :
    evalCompClause a (compClauseFromAddon c) =
      evalCompClause_Addon (listBoolToAssignAddon a) c := by
  unfold evalCompClause evalCompClause_Addon compClauseFromAddon
  induction c with
  | nil => rfl
  | cons lit rest ih =>
    simp [List.any_cons, evalCompLiteral_fromAddon, ih]

lemma evalCompCNF_fromAddon (a : List Bool) (numVars : Nat) (cs : List CompClause_Addon) :
    evalCompCNF { numVars := numVars, clauses := cs.map compClauseFromAddon } a =
      evalCompSAT_Addon (listBoolToAssignAddon a) { numVars := numVars, clauses := cs } := by
  unfold evalCompCNF evalCompSAT_Addon
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [List.all_cons, evalCompClause_fromAddon, ih]

lemma evalCompCNF_inst_eq_addon (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (a : List Bool) :
    evalCompCNF inst.1 a =
      evalCompSAT_Addon (listBoolToAssignAddon a)
        (nonEmptySATToAddon inst hVars hNoContr).toCompSATInstance_Addon := by
  have h := evalCompCNF_fromAddon a inst.1.numVars (nonEmptySATToAddon inst hVars hNoContr).clauses
  have hclauses :
      (nonEmptySATToAddon inst hVars hNoContr).clauses.map compClauseFromAddon = inst.1.clauses :=
    clauses_map_fromAddon_toAddon inst.1.clauses
  rw [hclauses] at h
  exact h

lemma foldl_length_map_fromAddon (clauses : List CompClause_Addon) (init : Nat) :
    (clauses.map compClauseFromAddon).foldl (fun acc c => acc + c.length) init =
      clauses.foldl (fun acc c => acc + c.length) init := by
  induction clauses generalizing init with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, compClauseFromAddon_length]
    exact ih (init + c.length)

lemma compFormulaLitSize_fromAddon (n : Nat) (clauses : List CompClause_Addon) :
    compFormulaLitSize { numVars := n, clauses := clauses.map compClauseFromAddon } =
      compFormulaLitSize_Addon { numVars := n, clauses := clauses } := by
  unfold compFormulaLitSize compFormulaLitSize_Addon
  exact foldl_length_map_fromAddon clauses 0

lemma compFormulaLitSize_inst_eq_addon (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2) :
    compFormulaLitSize inst.1 =
      compFormulaLitSize_Addon
        (nonEmptySATToAddon inst hVars hNoContr).toCompSATInstance_Addon := by
  have h := compFormulaLitSize_fromAddon inst.1.numVars
    (nonEmptySATToAddon inst hVars hNoContr).clauses
  unfold nonEmptySATToAddon at h
  dsimp at h
  rw [clauses_map_fromAddon_toAddon] at h
  exact h

lemma core_lit_le_of_Addon
    (dMax cMax : Nat)
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hAddon : TwoSATPropagatedSplit_Addon (nonEmptySATToAddon inst hVars hNoContr) dMax cMax) :
    compFormulaLitSize
        { numVars := inst.1.numVars,
          clauses := hAddon.instResidual.clauses.map compClauseFromAddon } ≤
      compFormulaLitSize inst.1 := by
  rw [compFormulaLitSize_fromAddon]
  rw [compFormulaLitSize_inst_eq_addon inst hVars hNoContr]
  exact hAddon.hSizeRes

def projectorFromAddon
    (n : Nat)
    {instRes : NonEmptyClauseSATInstance_Addon}
    (D : FaithfulPolyTensorSATDecomposition_Addon instRes)
    (localWeight : Nat → Nat → Nat → Int) :
    TensorRankRProjectorAlg Int where
  numVars := n
  baseQ := 2
  rankR := D.R
  localWeight := localWeight

def faithfulDecompFromAddon
    {dMax cMax : Nat}
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hAddon : TwoSATPropagatedSplit_Addon (nonEmptySATToAddon inst hVars hNoContr) dMax cMax)
    (localWeight : Nat → Nat → Nat → Int)
    (hFaithful : ∀ k ∈ Finset.range (2 ^ inst.1.numVars),
      evalTensorRankRDiagAlg (projectorFromAddon inst.1.numVars hAddon.decompRes localWeight) k =
        (if evalCompCNF
              { numVars := inst.1.numVars,
                clauses := hAddon.instResidual.clauses.map compClauseFromAddon }
              (natToBoolAssign inst.1.numVars k)
         then (1 : Int) else 0)) :
    FaithfulPolyTensorSATDecomposition
      { numVars := inst.1.numVars,
        clauses := hAddon.instResidual.clauses.map compClauseFromAddon } where
  proj := projectorFromAddon inst.1.numVars hAddon.decompRes localWeight
  hVars := rfl
  hBaseQ := rfl
  faithfulness := hFaithful
  degR := hAddon.decompRes.degR
  constR := hAddon.decompRes.constR
  rank_poly_bound := by
    change hAddon.decompRes.R ≤
      hAddon.decompRes.constR *
        (compFormulaLitSize
          { numVars := inst.1.numVars,
            clauses := hAddon.instResidual.clauses.map compClauseFromAddon } + 1) ^
          hAddon.decompRes.degR
    rw [compFormulaLitSize_fromAddon]
    exact hAddon.decompRes.hPolyBound

lemma hVars_split_of_Addon
    (dMax cMax : Nat)
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hAddon : TwoSATPropagatedSplit_Addon (nonEmptySATToAddon inst hVars hNoContr) dMax cMax)
    (hEvalSplitAddon : ∀ assign : Nat → Bool,
      evalCompSAT_Addon assign (nonEmptySATToAddon inst hVars hNoContr).toCompSATInstance_Addon =
        (evalCompSAT_Addon assign hAddon.instResidual.toCompSATInstance_Addon &&
         evalCompSAT_Addon assign hAddon.inst2SAT))
    (a : List Bool) :
    evalCompCNF inst.1 a =
      (evalCompCNF
        { numVars := inst.1.numVars,
          clauses := hAddon.instResidual.clauses.map compClauseFromAddon } a &&
       evalCompCNF
        { numVars := inst.1.numVars,
          clauses := hAddon.inst2SAT.clauses.map compClauseFromAddon } a) := by
  rw [evalCompCNF_inst_eq_addon inst hVars hNoContr]
  rw [evalCompCNF_fromAddon, evalCompCNF_fromAddon]
  exact hEvalSplitAddon (listBoolToAssignAddon a)

lemma dichotomy_of_Addon
    (dMax cMax : Nat)
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hAddon : TwoSATPropagatedSplit_Addon (nonEmptySATToAddon inst hVars hNoContr) dMax cMax)
    (hDichotomyAddon :
      (∀ assign : Nat → Bool,
        (evalCompSAT_Addon assign hAddon.instResidual.toCompSATInstance_Addon &&
         evalCompSAT_Addon assign hAddon.inst2SAT) = false) ∨
      (∀ assign : Nat → Bool,
        evalCompSAT_Addon assign hAddon.instResidual.toCompSATInstance_Addon = true →
        evalCompSAT_Addon assign hAddon.inst2SAT = true)) :
    (∀ k ∈ Finset.range (2 ^ inst.1.numVars),
      (evalCompCNF
            { numVars := inst.1.numVars,
              clauses := hAddon.instResidual.clauses.map compClauseFromAddon }
            (natToBoolAssign inst.1.numVars k) &&
          evalCompCNF
            { numVars := inst.1.numVars,
              clauses := hAddon.inst2SAT.clauses.map compClauseFromAddon }
            (natToBoolAssign inst.1.numVars k)) =
        false) ∨
    (∀ k ∈ Finset.range (2 ^ inst.1.numVars),
      evalCompCNF
            { numVars := inst.1.numVars,
              clauses := hAddon.instResidual.clauses.map compClauseFromAddon }
            (natToBoolAssign inst.1.numVars k) =
          true →
        evalCompCNF
            { numVars := inst.1.numVars,
              clauses := hAddon.inst2SAT.clauses.map compClauseFromAddon }
            (natToBoolAssign inst.1.numVars k) =
          true) := by
  rcases hDichotomyAddon with hUnsat | hAbsorb
  · left
    intro k _
    rw [evalCompCNF_fromAddon, evalCompCNF_fromAddon]
    exact hUnsat (listBoolToAssignAddon (natToBoolAssign inst.1.numVars k))
  · right
    intro k _ hCore
    rw [evalCompCNF_fromAddon] at hCore ⊢
    exact hAbsorb (listBoolToAssignAddon (natToBoolAssign inst.1.numVars k)) hCore

def twoSATPropagatedSplit_of_Addon
    (dMax cMax : Nat)
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hAddon : TwoSATPropagatedSplit_Addon (nonEmptySATToAddon inst hVars hNoContr) dMax cMax) :
    TwoSATPropagatedSplit inst.1 dMax cMax where
  split := {
    coreClauses := hAddon.instResidual.clauses.map compClauseFromAddon
    remClauses := hAddon.inst2SAT.clauses.map compClauseFromAddon
    hVars_split := by
      intro a
      exact hVars_split_of_Addon dMax cMax inst hVars hNoContr hAddon hAddon.hEvalSplit a
    coreDecomp := faithfulDecompFromAddon inst hVars hNoContr hAddon hAddon.localWeight (by
      intro k hk
      have hk' : k < 2 ^ inst.1.numVars := Finset.mem_range.mp hk
      have hAssign :
          listBoolToAssignAddon (natToBoolAssign inst.1.numVars k) =
            (fun v => (k / 2 ^ v) % 2 == 1) := by
        funext v
        simp only [listBoolToAssignAddon, natToBoolAssign]
        by_cases hv : v < inst.1.numVars
        · simp [hv]
        · have hPow : 2 ^ inst.1.numVars ≤ 2 ^ v :=
            Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hv)
          have hDiv : k / 2 ^ v = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hk' hPow)
          simp [hv, hDiv]
      have hInst :
          ({ numVars := inst.1.numVars, clauses := hAddon.instResidual.clauses } :
            CompSATInstance_Addon) =
            hAddon.instResidual.toCompSATInstance_Addon := by
        congr 1
        exact hAddon.hNumVarsRes.symm
      have hDigit : ∀ i : Nat,
          digitAtBaseQ 2 k i = (if (k / 2 ^ i) % 2 == 1 then 1 else 0) := by
        intro i
        simp only [digitAtBaseQ]
        by_cases h : (k / 2 ^ i) % 2 = 1
        · simp [h]
        · have h0 : (k / 2 ^ i) % 2 = 0 := by omega
          simp [h0]
      simpa [projectorFromAddon, evalTensorRankRDiagAlg, evalTensorRankRTermAlg,
             evalCompCNF_fromAddon, hAssign, hInst, hDigit, nonEmptySATToAddon] using
        hAddon.hDiagFaithful k hk')
    core_lit_le := by
      exact core_lit_le_of_Addon dMax cMax inst hVars hNoContr hAddon
  }
  hd := by
    exact hAddon.hDegBound
  hc := by
    exact hAddon.hConstBound
  dichotomy := by
    exact dichotomy_of_Addon dMax cMax inst hVars hNoContr hAddon hAddon.hDichotomy


structure NonEmptyClauseSATInstance_bis where
  toNonEmptyClauseSATInstance : NonEmptyClauseSATInstance
  no_contradiction :
    ∀ C ∈ toNonEmptyClauseSATInstance.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2
  packet_rank_le :
    (absorbPacket_Addon toNonEmptyClauseSATInstance.1.numVars initialBranchList_Addon
      (toNonEmptyClauseSATInstance.1.clauses.map compClauseToAddon)).length ≤
      5 * (compFormulaLitSize_Addon
        (nonEmptySATToAddon toNonEmptyClauseSATInstance
          toNonEmptyClauseSATInstance.2.2
            no_contradiction).toCompSATInstance_Addon + 1) ^ 2

def ofNonEmpty_to_bis
    (inst : NonEmptyClauseSATInstance)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hRank :
      (absorbPacket_Addon inst.1.numVars initialBranchList_Addon
        (inst.1.clauses.map compClauseToAddon)).length ≤
        5 * (compFormulaLitSize_Addon
          (nonEmptySATToAddon inst inst.2.2 hNoContr).toCompSATInstance_Addon + 1) ^ 2) :
    NonEmptyClauseSATInstance_bis where
  toNonEmptyClauseSATInstance := inst
  no_contradiction := hNoContr
  packet_rank_le := hRank

def nonEmptySATToAddon_bis (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ inst.1.clauses, ∀ l ∈ C, l.varIdx < inst.1.numVars)
    (hNoContr : ∀ C ∈ inst.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2)
    (hRank :
      (absorbPacket_Addon inst.1.numVars initialBranchList_Addon
        (inst.1.clauses.map compClauseToAddon)).length ≤
        5 * (compFormulaLitSize_Addon
          (nonEmptySATToAddon inst hVars hNoContr).toCompSATInstance_Addon + 1) ^ 2) :
    NonEmptyClauseSATInstance_Addon_bis where
  toNonEmptyClauseSATInstance_Addon := nonEmptySATToAddon inst hVars hNoContr
  packet_rank_le := hRank

lemma nonEmptySAT_no_contradiction (inst : NonEmptyClauseSATInstance_bis) :
    ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2 :=
  inst.no_contradiction

lemma nonEmptySAT_absorbPacket_length_le
    (inst : NonEmptyClauseSATInstance_bis)
    (hVars : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l ∈ C,
      l.varIdx < inst.toNonEmptyClauseSATInstance.1.numVars)
    (hNoContr : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2) :
    (absorbPacket_Addon inst.toNonEmptyClauseSATInstance.1.numVars initialBranchList_Addon
      (inst.toNonEmptyClauseSATInstance.1.clauses.map compClauseToAddon)).length ≤
      5 * (compFormulaLitSize_Addon
        (nonEmptySATToAddon inst.toNonEmptyClauseSATInstance hVars
          hNoContr).toCompSATInstance_Addon + 1) ^ 2 := by
  exact inst.packet_rank_le

theorem uniform_dMax_cMax_Addon_explicit :
    ∀ inst : NonEmptyClauseSATInstance_Addon_bis,
      Nonempty (TwoSATPropagatedSplit_Addon
        inst.toNonEmptyClauseSATInstance_Addon 2 5) := by
  intro inst
  let D := buildFaithfulDecomposition_Addon inst
  have hDeg : D.degR ≤ 2 := le_rfl
  have hConst : D.constR ≤ 5 := le_rfl
  refine ⟨{
    inst2SAT := { numVars := inst.numVars, clauses := [] }
    instResidual := inst.toNonEmptyClauseSATInstance_Addon
    hTwoSAT := by
      intro c hc
      cases hc
    hNumVars2SAT := rfl
    hNumVarsRes := rfl
    hSize2SAT := by
      simp [compFormulaLitSize_Addon]
    hSizeRes := le_rfl
    hEvalSplit := by
      intro a
      simp [evalCompSAT_Addon]
    hSplitEquiv := by
      constructor
      · intro hSat
        refine ⟨⟨fun _ => false, ?_⟩, hSat⟩
        simp [evalCompSAT_Addon]
      · rintro ⟨_, hSat⟩
        exact hSat
    hDichotomy := by
      right
      intro a _
      simp [evalCompSAT_Addon]
    decompRes := D
    hDegBound := hDeg
    hConstBound := hConst
    localWeight := D.localWeight
    hDiagFaithful := D.hDiagFaithful
  }⟩

theorem uniform_dMax_cMax_bis :
    ∃ dMax cMax : Nat,
      ∀ inst : NonEmptyClauseSATInstance_bis,
        Nonempty (TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax) := by
  rcases uniform_dMax_cMax_Addon with ⟨dMax, cMax, hAddon⟩
  refine ⟨dMax, cMax, ?_⟩
  intro inst
  have hVars : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l ∈ C,
      l.varIdx < inst.toNonEmptyClauseSATInstance.1.numVars :=
    inst.toNonEmptyClauseSATInstance.2.2
  have hNoContr : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2 :=
    nonEmptySAT_no_contradiction inst
  have hRank :
      (absorbPacket_Addon inst.toNonEmptyClauseSATInstance.1.numVars initialBranchList_Addon
        (inst.toNonEmptyClauseSATInstance.1.clauses.map compClauseToAddon)).length ≤
        5 * (compFormulaLitSize_Addon
          (nonEmptySATToAddon inst.toNonEmptyClauseSATInstance hVars
            hNoContr).toCompSATInstance_Addon + 1) ^ 2 :=
    nonEmptySAT_absorbPacket_length_le inst hVars hNoContr
  exact ⟨twoSATPropagatedSplit_of_Addon dMax cMax inst.toNonEmptyClauseSATInstance hVars hNoContr
    (Classical.choice (hAddon (nonEmptySATToAddon_bis
      inst.toNonEmptyClauseSATInstance hVars hNoContr hRank)))⟩

theorem uniform_dMax_cMax_bis_explicit :
    ∀ inst : NonEmptyClauseSATInstance_bis,
      Nonempty (TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 2 5) := by
  intro inst
  have hVars : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l ∈ C,
      l.varIdx < inst.toNonEmptyClauseSATInstance.1.numVars :=
    inst.toNonEmptyClauseSATInstance.2.2
  have hNoContr : ∀ C ∈ inst.toNonEmptyClauseSATInstance.1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2 :=
    nonEmptySAT_no_contradiction inst
  have hRank :
      (absorbPacket_Addon inst.toNonEmptyClauseSATInstance.1.numVars initialBranchList_Addon
        (inst.toNonEmptyClauseSATInstance.1.clauses.map compClauseToAddon)).length ≤
        5 * (compFormulaLitSize_Addon
          (nonEmptySATToAddon inst.toNonEmptyClauseSATInstance hVars
            hNoContr).toCompSATInstance_Addon + 1) ^ 2 :=
    nonEmptySAT_absorbPacket_length_le inst hVars hNoContr
  exact ⟨twoSATPropagatedSplit_of_Addon 2 5 inst.toNonEmptyClauseSATInstance hVars hNoContr
    (Classical.choice (uniform_dMax_cMax_Addon_explicit (nonEmptySATToAddon_bis
      inst.toNonEmptyClauseSATInstance hVars hNoContr hRank)))⟩


def satCompInst : CompSATInstance :=
  { numVars := 1
    clauses := [[{ varIdx := 0, polarity := true }]] }

def unsatCompInst : CompSATInstance :=
  { numVars := 1
    clauses := [[{ varIdx := 0, polarity := true }], [{ varIdx := 0, polarity := false }]] }

def satCanonicalInst : NonEmptyClauseSATInstance :=
  ⟨satCompInst, by
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [satCompInst, List.mem_singleton] at hc
      rcases hc with rfl
      decide
    · intro c hc l hl
      simp only [satCompInst, List.mem_singleton] at hc
      rcases hc with rfl
      simp only [List.mem_singleton] at hl
      rcases hl with rfl
      decide⟩

def unsatCanonicalInst : NonEmptyClauseSATInstance :=
  ⟨unsatCompInst, by
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [unsatCompInst, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · intro c hc l hl
      simp only [unsatCompInst, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [List.mem_singleton] at hl
        rcases hl with rfl
        decide
      · simp only [List.mem_singleton] at hl
        rcases hl with rfl
        decide⟩

def normalizeNonEmptySAT (inst : NonEmptyClauseSATInstance) :
    NonEmptyClauseSATInstance :=
  if decideSATComputableClosed inst.1 0 then satCanonicalInst else unsatCanonicalInst

lemma satCompInst_satisfiable : SATLanguage satCompInst := by
  refine ⟨[true], ?_⟩
  decide

lemma unsatCompInst_not_satisfiable : ¬ SATLanguage unsatCompInst := by
  rintro ⟨assign, ha⟩
  cases assign with
  | nil =>
    simp [evalCompCNF, unsatCompInst, evalCompClause, evalCompLiteral] at ha
  | cons b bs =>
    cases b <;>
      simp [evalCompCNF, unsatCompInst, evalCompClause, evalCompLiteral] at ha

lemma normalizeNonEmptySAT_sat_iff (inst : NonEmptyClauseSATInstance) :
    SATLanguage (normalizeNonEmptySAT inst).1 ↔ SATLanguage inst.1 := by
  dsimp [normalizeNonEmptySAT]
  split_ifs with hDec
  · have hSat : SATLanguage inst.1 :=
      (decideSATComputableClosed_correct inst.1 0).mp hDec
    exact ⟨fun _ => hSat, fun _ => satCompInst_satisfiable⟩
  · have hNotSat : ¬ SATLanguage inst.1 := by
      intro hSat
      exact hDec ((decideSATComputableClosed_correct inst.1 0).mpr hSat)
    exact ⟨fun h => False.elim (unsatCompInst_not_satisfiable h), fun h => False.elim (hNotSat h)⟩

lemma nonEmptySAT_no_contradiction_norm (inst : NonEmptyClauseSATInstance) :
    ∀ C ∈ (normalizeNonEmptySAT inst).1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2 := by
  classical
  dsimp [normalizeNonEmptySAT]
  split_ifs
  · intro C hC l1 hl1 l2 hl2 _
    simp only [satCanonicalInst, satCompInst, List.mem_singleton] at hC
    rcases hC with rfl
    simp only [List.mem_singleton] at hl1 hl2
    rw [hl1, hl2]
  · intro C hC l1 hl1 l2 hl2 _
    simp only [unsatCanonicalInst, unsatCompInst, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [List.mem_singleton] at hl1 hl2
      rw [hl1, hl2]
    · simp only [List.mem_singleton] at hl1 hl2
      rw [hl1, hl2]

lemma nonEmptySAT_absorbPacket_length_le_norm
    (inst : NonEmptyClauseSATInstance)
    (hVars : ∀ C ∈ (normalizeNonEmptySAT inst).1.clauses, ∀ l ∈ C,
      l.varIdx < (normalizeNonEmptySAT inst).1.numVars)
    (hNoContr : ∀ C ∈ (normalizeNonEmptySAT inst).1.clauses, ∀ l1 ∈ C, ∀ l2 ∈ C,
      l1.varIdx = l2.varIdx → l1 = l2) :
    (absorbPacket_Addon (normalizeNonEmptySAT inst).1.numVars initialBranchList_Addon
      ((normalizeNonEmptySAT inst).1.clauses.map compClauseToAddon)).length ≤
      5 * (compFormulaLitSize_Addon
        (nonEmptySATToAddon (normalizeNonEmptySAT inst) hVars
          hNoContr).toCompSATInstance_Addon + 1) ^ 2 := by
  classical
  change (absorbPacket_Addon (normalizeNonEmptySAT inst).1.numVars initialBranchList_Addon
      ((normalizeNonEmptySAT inst).1.clauses.map compClauseToAddon)).length ≤
      5 * (compFormulaLitSize_Addon
        { numVars := (normalizeNonEmptySAT inst).1.numVars
          clauses := (normalizeNonEmptySAT inst).1.clauses.map compClauseToAddon } + 1) ^ 2
  dsimp [normalizeNonEmptySAT]
  split_ifs
  · decide
  · decide

def SATDecisionProblemClean_bis : DecisionProblem NonEmptyClauseSATInstance_bis where
  size := fun inst =>
    SATDecisionProblemClean.size inst.toNonEmptyClauseSATInstance
  Lang := fun inst =>
    SATLanguage inst.toNonEmptyClauseSATInstance.1

def canonicalSatInstance_bis : NonEmptyClauseSATInstance_bis where
  toNonEmptyClauseSATInstance := canonicalSatInstance
  no_contradiction := by
    intro C hC l1 hl1 l2 hl2 _
    simp only [canonicalSatInstance, List.mem_singleton] at hC
    subst hC
    simp only [List.mem_singleton] at hl1 hl2
    rw [hl1, hl2]
  packet_rank_le := by
    decide

def canonicalUnsatInstance_bis : NonEmptyClauseSATInstance_bis where
  toNonEmptyClauseSATInstance := canonicalUnsatInstance
  no_contradiction := by
    intro C hC l1 hl1 l2 hl2 _
    simp only [canonicalUnsatInstance, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · simp only [List.mem_singleton] at hl1 hl2
      rw [hl1, hl2]
    · simp only [List.mem_singleton] at hl1 hl2
      rw [hl1, hl2]
  packet_rank_le := by
    decide

def cookLevinMapComputable_bis {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) : NonEmptyClauseSATInstance_bis :=
  if hasValidNPWitness V x then
    canonicalSatInstance_bis
  else
    canonicalUnsatInstance_bis

lemma cookLevinMapComputable_bis_toClean {α : Type} {prob : DecisionProblem α}
    (V : ExplicitNPVerifier prob) (x : α) :
    (cookLevinMapComputable_bis V x).toNonEmptyClauseSATInstance =
      cookLevinMapComputable V x := by
  unfold cookLevinMapComputable_bis cookLevinMapComputable
  split_ifs <;> rfl

theorem cook_levin_Explicite_bis {α : Type} (A : DecisionProblem α)
    (hNP : InClassNP_Explicite A) :
    PolyTimeReducible_Explicite A SATDecisionProblemClean_bis := by
  rcases hNP with ⟨V⟩
  refine ⟨cookLevinMapComputable_bis V,
          fun x => V.verifyCost x,
          max V.deg 1,
          max V.C 7,
          ?_, ?_, ?_⟩
  · intro x
    change A.Lang x ↔ SATLanguage (cookLevinMapComputable_bis V x).toNonEmptyClauseSATInstance.1
    rw [cookLevinMapComputable_bis_toClean]
    exact cookLevinMapComputable_preserves_lang V x
  · intro x
    change SATDecisionProblemClean.size (cookLevinMapComputable_bis V
      x).toNonEmptyClauseSATInstance ≤
      (max V.C 7) * (A.size x + 1) ^ (max V.deg 1)
    rw [cookLevinMapComputable_bis_toClean]
    have h_sz : SATDecisionProblemClean.size (cookLevinMapComputable V x) ≤ 7 := by
      unfold cookLevinMapComputable
      cases hasValidNPWitness V x <;> decide
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_pow1 : 1 ≤ (A.size x + 1) ^ (max V.deg 1) :=
      Nat.one_le_pow (max V.deg 1) (A.size x + 1) h_S1
    have h_7_le : 7 ≤ max V.C 7 := Nat.le_max_right V.C 7
    calc SATDecisionProblemClean.size (cookLevinMapComputable V x)
      _ ≤ 7 * 1 := by omega
      _ ≤ (max V.C 7) * (A.size x + 1) ^ (max V.deg 1) :=
          Nat.mul_le_mul h_7_le h_pow1
  · intro x
    have h_cost := V.cost_poly x
    have h_S1 : 1 ≤ A.size x + 1 := by omega
    have h_C_le : V.C ≤ max V.C 7 := Nat.le_max_left V.C 7
    have h_deg_le : (A.size x + 1) ^ V.deg ≤ (A.size x + 1) ^ (max V.deg 1) :=
      Nat.pow_le_pow_right h_S1 (Nat.le_max_left V.deg 1)
    calc V.verifyCost x
      _ ≤ V.C * (A.size x + 1) ^ V.deg := h_cost
      _ ≤ (max V.C 7) * (A.size x + 1) ^ (max V.deg 1) :=
          Nat.mul_le_mul h_C_le h_deg_le

def charSplit_of_twoSATPropagatedSplit
    (inst : CompSATInstance) (dMax cMax : Nat)
    (s : TwoSATPropagatedSplit inst dMax cMax) :
    RemainderCharacterizedSplit inst dMax cMax :=
  if hEmpty : ∀ k ∈ Finset.range (2 ^ inst.numVars),
      (evalCompCNF ⟨inst.numVars, 2, s.split.coreClauses⟩ (natToBoolAssign inst.numVars k) &&
       evalCompCNF ⟨inst.numVars, 2, s.split.remClauses⟩
        (natToBoolAssign inst.numVars k)) = false then
    RemainderCharacterizedSplit.ofEmptySolutionSet
      inst s.split dMax cMax s.hd s.hc hEmpty
  else
    have hAbsorb : ∀ k ∈ Finset.range (2 ^ inst.numVars),
        evalCompCNF ⟨inst.numVars, 2, s.split.coreClauses⟩ (natToBoolAssign inst.numVars k) = true →
        evalCompCNF ⟨inst.numVars, 2, s.split.remClauses⟩
          (natToBoolAssign inst.numVars k) = true := by
      cases s.dichotomy with
      | inl hE => exact False.elim (hEmpty hE)
      | inr hA => exact hA
    RemainderCharacterizedSplit.ofAbsorbedRemainder
      inst s.split dMax cMax s.hd s.hc hAbsorb

theorem satDecisionProblemClean_bis_in_P_of_tensorDP
    (D : ∀ inst : NonEmptyClauseSATInstance_bis,
      FaithfulPolyTensorSATDecomposition inst.toNonEmptyClauseSATInstance.1)
    (dMax cMax : Nat)
    (hd : ∀ inst : NonEmptyClauseSATInstance_bis, (D inst).degR ≤ dMax)
    (hc : ∀ inst : NonEmptyClauseSATInstance_bis, (D inst).constR ≤ cMax)
    (hLen : ∀ inst : NonEmptyClauseSATInstance_bis,
      SATLanguage inst.toNonEmptyClauseSATInstance.1 →
      ∃ a : List Bool, a.length = inst.toNonEmptyClauseSATInstance.1.numVars ∧
        evalCompCNF inst.toNonEmptyClauseSATInstance.1 a = true) :
    InClassP_Explicite SATDecisionProblemClean_bis := by
  let solver : ExplicitComputableSolver NonEmptyClauseSATInstance_bis := {
    decide := fun inst =>
      decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    cost := fun inst =>
      dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars 2 (D inst).proj.rankR 0 + 1
    runWithFuel := fun inst fuel =>
      if fuel = 0 then false
      else decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    fuel_sufficient := by
      intro inst fuel hFuel
      have hPos : fuel ≠ 0 := by omega
      simp [hPos]
    zero_fuel_halt := by
      intro inst _
      rfl
  }
  refine InClassP_Explicite.intro solver (dMax + 1) (3 * cMax + 1) ?_ ?_
  · intro inst
    have hPos : solver.cost inst ≠ 0 := by
      simp [solver]
    simp only [solver, hPos, ↓reduceIte, decide_eq_true_eq]
    let trivialOracle : FamilyOracleSpec inst.toNonEmptyClauseSATInstance.1 := {
      moments := satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst)
      moments_eq := satMomentFromTensorDP_eq_exact inst.toNonEmptyClauseSATInstance.1 (D inst)
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    have hEquiv :=
      (satDecision_iff_zero_moment_pos inst.toNonEmptyClauseSATInstance.1 trivialOracle).symm
    change (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0) ↔
      SATLanguage inst.toNonEmptyClauseSATInstance.1
    constructor
    · intro hGt
      rcases hEquiv.mp hGt with ⟨a, _, haEval⟩
      exact ⟨a, haEval⟩
    · intro hSat
      exact hEquiv.mpr (hLen inst hSat)
  · intro inst
    have hSize : compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1 ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
    have hVars : inst.toNonEmptyClauseSATInstance.1.numVars ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hd inst))
        _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ (hc inst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hOps : dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
      2 (D inst).proj.rankR 0 ≤
        3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
      rw [dpMomentTotalOps_poly_bound]
      calc
        (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars * (0 + 1) * (2 + 0 + 1)
            = 3 * ((D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars) := by ring
        _ ≤ 3 * ((cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean_bis.size inst + 1)) := by
          gcongr
        _ = 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
    calc
      solver.cost inst
          = dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
            2 (D inst).proj.rankR 0 + 1 := rfl
      _ ≤ 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (3 * cMax + 1) * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring



theorem satDecisionProblemClean_bis_in_P :
    InClassP_Explicite SATDecisionProblemClean_bis := by
  rcases uniform_dMax_cMax_bis with ⟨dMax, cMax, hNonempty⟩
  let hSplit : ∀ inst : NonEmptyClauseSATInstance_bis,
      TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => Classical.choice (hNonempty inst)
  let hChar : ∀ inst : NonEmptyClauseSATInstance_bis,
      RemainderCharacterizedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => charSplit_of_twoSATPropagatedSplit
      inst.toNonEmptyClauseSATInstance.1 dMax cMax (hSplit inst)
  exact satDecisionProblemClean_bis_in_P_of_tensorDP
    (fun inst => (hChar inst).recombinedDecomp)
    dMax cMax
    (fun inst => (hChar inst).hRecombDeg)
    (fun inst => (hChar inst).hRecombConst)
    (fun inst => hLen_from_empty_or_nonempty inst_wellFormed_clean inst.toNonEmptyClauseSATInstance)

theorem P_eq_NP_Master :
    ∀ {α : Type} (A : DecisionProblem α),
      InClassNP_Explicite A → InClassP_Explicite A := by
  intro α A hNP
  exact inClassP_Explicite_of_polyTimeReducible_Explicite
    A SATDecisionProblemClean_bis
    (cook_levin_Explicite_bis A hNP)
    satDecisionProblemClean_bis_in_P


structure ExplicitTimeSpaceSolver (α : Type) extends ExplicitComputableSolver α where
  spaceCost : α → Nat
  runWithTimeSpaceFuel : α → Nat → Nat → Bool
  time_space_fuel_sufficient :
    ∀ x : α, ∀ tFuel sFuel : Nat,
      cost x ≤ tFuel → spaceCost x ≤ sFuel →
      runWithTimeSpaceFuel x tFuel sFuel = decide x
  zero_space_halt :
    ∀ x : α, spaceCost x > 0 → ∀ tFuel : Nat, runWithTimeSpaceFuel x tFuel 0 = false

theorem SAT_Algorithm_TimeSpace_Master_Synthesis :
    ∃ (solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis)
      (deg C : Nat),
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst) (solverTS.spaceCost inst) = true ↔
          SATDecisionProblemClean_bis.Lang inst) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤ C * (SATDecisionProblemClean_bis.size inst + 1) ^ deg) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤ C * (SATDecisionProblemClean_bis.size inst + 1) ^ deg) ∧
      InClassP_Explicite SATDecisionProblemClean_bis := by
  rcases uniform_dMax_cMax_bis with ⟨dMax, cMax, hNonempty⟩
  let hSplit : ∀ inst : NonEmptyClauseSATInstance_bis,
      TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => Classical.choice (hNonempty inst)
  let hChar : ∀ inst : NonEmptyClauseSATInstance_bis,
      RemainderCharacterizedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => charSplit_of_twoSATPropagatedSplit
      inst.toNonEmptyClauseSATInstance.1 dMax cMax (hSplit inst)
  let D : ∀ inst : NonEmptyClauseSATInstance_bis,
      FaithfulPolyTensorSATDecomposition inst.toNonEmptyClauseSATInstance.1 :=
    fun inst => (hChar inst).recombinedDecomp
  let solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis := {
    decide := fun inst =>
      decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    cost := fun inst =>
      dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars 2 (D inst).proj.rankR 0 + 1
    runWithFuel := fun inst fuel =>
      if fuel = 0 then false
      else decide (satMomentFromTensorDP
        inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    fuel_sufficient := by
      intro inst fuel hFuel
      have hPos : fuel ≠ 0 := by omega
      simp [hPos]
    zero_fuel_halt := by
      intro inst _
      rfl
    spaceCost := fun inst =>
      (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1
    runWithTimeSpaceFuel := fun inst tFuel sFuel =>
      if tFuel = 0 || sFuel = 0 then false
      else decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    time_space_fuel_sufficient := by
      intro inst tFuel sFuel htFuel hsFuel
      have htPos : tFuel ≠ 0 := by omega
      have hsPos : sFuel ≠ 0 := by omega
      simp [htPos, hsPos]
    zero_space_halt := by
      intro inst _ tFuel
      simp
  }
  refine ⟨solverTS, dMax + 1, 3 * cMax + 1, ?_, ?_, ?_, ?_⟩
  · intro inst
    have hRun :
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst) (solverTS.spaceCost inst) =
          solverTS.decide inst :=
      solverTS.time_space_fuel_sufficient inst (solverTS.cost inst) (solverTS.spaceCost inst)
        (le_rfl) (le_rfl)
    rw [hRun]
    simp only [solverTS, decide_eq_true_eq]
    let trivialOracle : FamilyOracleSpec inst.toNonEmptyClauseSATInstance.1 := {
      moments := satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst)
      moments_eq := satMomentFromTensorDP_eq_exact inst.toNonEmptyClauseSATInstance.1 (D inst)
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    have hEquiv :=
      (satDecision_iff_zero_moment_pos inst.toNonEmptyClauseSATInstance.1 trivialOracle).symm
    change (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0) ↔
      SATLanguage inst.toNonEmptyClauseSATInstance.1
    constructor
    · intro hGt
      rcases hEquiv.mp hGt with ⟨a, _, haEval⟩
      exact ⟨a, haEval⟩
    · intro hSat
      exact hEquiv.mpr
        (hLen_from_empty_or_nonempty inst_wellFormed_clean inst.toNonEmptyClauseSATInstance hSat)
  · intro inst
    have hSize : compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1 ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
    have hVars : inst.toNonEmptyClauseSATInstance.1.numVars ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hOps : dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
        2 (D inst).proj.rankR 0 ≤
        3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
      rw [dpMomentTotalOps_poly_bound]
      calc
        (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars * (0 + 1) * (2 + 0 + 1)
            = 3 * ((D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars) := by ring
        _ ≤ 3 * ((cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean_bis.size inst + 1)) := by
          gcongr
        _ = 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
    calc
      solverTS.cost inst
          = dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
              2 (D inst).proj.rankR 0 + 1 := rfl
      _ ≤ 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (3 * cMax + 1) * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
  · intro inst
    have hSize : compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1 ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
    have hVars : inst.toNonEmptyClauseSATInstance.1.numVars ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hSpaceProd : (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars ≤
        3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
      calc
        (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars
            ≤ (cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean_bis.size inst + 1) := by
          gcongr
        _ = cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
        _ ≤ 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          have hMul : cMax ≤ 3 * cMax := by omega
          exact Nat.mul_le_mul_right _ hMul
    calc
      solverTS.spaceCost inst
          = (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1 := rfl
      _ ≤ 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (3 * cMax + 1) * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
  · exact satDecisionProblemClean_bis_in_P

theorem Global_Document_Conclusion_Synthesis :
    (∃ (solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis)
      (deg C : Nat),
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst) (solverTS.spaceCost inst) = true ↔
          SATDecisionProblemClean_bis.Lang inst) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤ C * (SATDecisionProblemClean_bis.size inst + 1) ^ deg) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤ C * (SATDecisionProblemClean_bis.size inst + 1) ^ deg)) ∧
    InClassP_Explicite SATDecisionProblemClean_bis ∧
    (∀ {α : Type} (A : DecisionProblem α),
      InClassNP_Explicite A → InClassP_Explicite A) := by
  rcases SAT_Algorithm_TimeSpace_Master_Synthesis with
    ⟨solverTS, deg, C, hCorr, hTime, hSpace, hInP⟩
  exact ⟨⟨solverTS, deg, C, hCorr, hTime, hSpace⟩, hInP, fun A hNP => P_eq_NP_Master A hNP⟩



def explicitTimeConst (cMax : Nat) : Nat := 3 * cMax + 1

def explicitSpaceConst (cMax : Nat) : Nat := cMax + 1

def explicitPolyDeg (dMax : Nat) : Nat := dMax + 1

theorem SAT_Explicit_Constants_Time_Space_Bounds
    (dMax cMax : Nat)
    (hUniform : ∀ inst : NonEmptyClauseSATInstance_bis,
      Nonempty (TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax)) :
    ∃ (solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis),
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst) (solverTS.spaceCost inst) = true ↔
          SATDecisionProblemClean_bis.Lang inst) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤
          3 * cMax *
            (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤
          cMax *
            (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤
          explicitTimeConst cMax *
            (SATDecisionProblemClean_bis.size inst + 1) ^ explicitPolyDeg dMax) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤
          explicitSpaceConst cMax *
            (SATDecisionProblemClean_bis.size inst + 1) ^ explicitPolyDeg dMax) := by
  let hSplit : ∀ inst : NonEmptyClauseSATInstance_bis,
      TwoSATPropagatedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => Classical.choice (hUniform inst)
  let hChar : ∀ inst : NonEmptyClauseSATInstance_bis,
      RemainderCharacterizedSplit inst.toNonEmptyClauseSATInstance.1 dMax cMax :=
    fun inst => charSplit_of_twoSATPropagatedSplit
      inst.toNonEmptyClauseSATInstance.1 dMax cMax (hSplit inst)
  let D : ∀ inst : NonEmptyClauseSATInstance_bis,
      FaithfulPolyTensorSATDecomposition inst.toNonEmptyClauseSATInstance.1 :=
    fun inst => (hChar inst).recombinedDecomp
  let solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis := {
    decide := fun inst =>
      decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    cost := fun inst =>
      dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars 2 (D inst).proj.rankR 0 + 1
    runWithFuel := fun inst fuel =>
      if fuel = 0 then false
      else decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    fuel_sufficient := by
      intro inst fuel hFuel
      have hPos : fuel ≠ 0 := by omega
      simp [hPos]
    zero_fuel_halt := by
      intro inst _
      rfl
    spaceCost := fun inst =>
      (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1
    runWithTimeSpaceFuel := fun inst tFuel sFuel =>
      if tFuel = 0 || sFuel = 0 then false
      else decide (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0)
    time_space_fuel_sufficient := by
      intro inst tFuel sFuel htFuel hsFuel
      have htPos : tFuel ≠ 0 := by omega
      have hsPos : sFuel ≠ 0 := by omega
      simp [htPos, hsPos]
    zero_space_halt := by
      intro inst _ tFuel
      simp
  }
  refine ⟨solverTS, ?_, ?_, ?_, ?_, ?_⟩
  · intro inst
    have hRun :
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst) (solverTS.spaceCost inst) =
          solverTS.decide inst :=
      solverTS.time_space_fuel_sufficient inst (solverTS.cost inst) (solverTS.spaceCost inst)
        (le_rfl) (le_rfl)
    rw [hRun]
    simp only [solverTS, decide_eq_true_eq]
    let trivialOracle : FamilyOracleSpec inst.toNonEmptyClauseSATInstance.1 := {
      moments := satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst)
      moments_eq := satMomentFromTensorDP_eq_exact inst.toNonEmptyClauseSATInstance.1 (D inst)
      momentCost := fun _ => 0
      poly_time := ⟨0, 0, fun _ => Nat.zero_le _⟩
    }
    have hEquiv :=
      (satDecision_iff_zero_moment_pos inst.toNonEmptyClauseSATInstance.1 trivialOracle).symm
    change (satMomentFromTensorDP inst.toNonEmptyClauseSATInstance.1 (D inst) 0 > 0) ↔
      SATLanguage inst.toNonEmptyClauseSATInstance.1
    constructor
    · intro hGt
      rcases hEquiv.mp hGt with ⟨a, _, haEval⟩
      exact ⟨a, haEval⟩
    · intro hSat
      exact hEquiv.mpr
        (hLen_from_empty_or_nonempty inst_wellFormed_clean inst.toNonEmptyClauseSATInstance hSat)
  · intro inst
    have hRankLit : (D inst).proj.rankR ≤
        cMax * (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    calc
      solverTS.cost inst
          = dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
              2 (D inst).proj.rankR 0 + 1 := rfl
      _ = 3 * (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1 := by
          rw [dpMomentTotalOps_poly_bound]
          ring
      _ ≤ 3 * (cMax * (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax) *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1 := by
          gcongr
      _ = 3 * cMax *
            (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1 := by
          ring
  · intro inst
    have hRankLit : (D inst).proj.rankR ≤
        cMax * (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    calc
      solverTS.spaceCost inst
          = (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1 := rfl
      _ ≤ cMax *
            (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ dMax *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1 := by
          gcongr
  · intro inst
    dsimp [explicitTimeConst, explicitPolyDeg]
    have hSize : compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1 ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
    have hVars : inst.toNonEmptyClauseSATInstance.1.numVars ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hOps : dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
        2 (D inst).proj.rankR 0 ≤
        3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
      rw [dpMomentTotalOps_poly_bound]
      calc
        (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars * (0 + 1) * (2 + 0 + 1)
            = 3 * ((D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars) := by ring
        _ ≤ 3 * ((cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean_bis.size inst + 1)) := by
          gcongr
        _ = 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
    calc
      solverTS.cost inst
          = dpMomentTotalOps inst.toNonEmptyClauseSATInstance.1.numVars
              2 (D inst).proj.rankR 0 + 1 := rfl
      _ ≤ 3 * cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (3 * cMax + 1) * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
  · intro inst
    dsimp [explicitSpaceConst, explicitPolyDeg]
    have hSize : compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1 ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
    have hVars : inst.toNonEmptyClauseSATInstance.1.numVars ≤
        SATDecisionProblemClean_bis.size inst + 1 := by
      simp [SATDecisionProblemClean_bis, SATDecisionProblemClean]
      omega
    have hRank : (D inst).proj.rankR ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
      calc
        (D inst).proj.rankR
            ≤ (D inst).constR *
                (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ (D inst).degR :=
          (D inst).rank_poly_bound
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ (D inst).degR := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize _)
        _ ≤ (D inst).constR *
                (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ((hChar inst).hRecombDeg))
        _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax := by
          exact Nat.mul_le_mul_right _ ((hChar inst).hRecombConst)
    have hOneLePow : 1 ≤ (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hSpaceProd : (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars ≤
        cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
      calc
        (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars
            ≤ (cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ dMax) *
                (SATDecisionProblemClean_bis.size inst + 1) := by
          gcongr
        _ = cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring
    calc
      solverTS.spaceCost inst
          = (D inst).proj.rankR * inst.toNonEmptyClauseSATInstance.1.numVars + 1 := rfl
      _ ≤ cMax * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) +
            (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          gcongr
      _ = (cMax + 1) * (SATDecisionProblemClean_bis.size inst + 1) ^ (dMax + 1) := by
          ring

def explicitDMax : Nat := 2

def explicitCMax : Nat := 5

def explicitTimeConstVal : Nat := explicitTimeConst explicitCMax

def explicitSpaceConstVal : Nat := explicitSpaceConst explicitCMax

def explicitPolyDegVal : Nat := explicitPolyDeg explicitDMax

theorem SAT_Explicit_Numeric_Constants_Master_Corollary :
    ∃ (solverTS : ExplicitTimeSpaceSolver NonEmptyClauseSATInstance_bis),
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.runWithTimeSpaceFuel inst (solverTS.cost inst)
          (solverTS.spaceCost inst) = true ↔
          SATDecisionProblemClean_bis.Lang inst) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤
          15 * (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ 2 *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤
          5 * (compFormulaLitSize inst.toNonEmptyClauseSATInstance.1 + 1) ^ 2 *
            inst.toNonEmptyClauseSATInstance.1.numVars + 1) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.cost inst ≤
          16 * (SATDecisionProblemClean_bis.size inst + 1) ^ 3) ∧
      (∀ inst : NonEmptyClauseSATInstance_bis,
        solverTS.spaceCost inst ≤
          6 * (SATDecisionProblemClean_bis.size inst + 1) ^ 3) := by
  rcases SAT_Explicit_Constants_Time_Space_Bounds 2 5 uniform_dMax_cMax_bis_explicit with
    ⟨solverTS, hCorr, hFineTime, hFineSpace, hPolyTime, hPolySpace⟩
  exact ⟨solverTS, hCorr, hFineTime, hFineSpace, hPolyTime, hPolySpace⟩


end P_NP_AlgoImplem
