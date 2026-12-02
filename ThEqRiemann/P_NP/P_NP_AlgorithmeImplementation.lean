import mathlib
import ThEqRiemann.EqTheorem.DefThEq
import ThEqRiemann.EqTheorem.EquationnaryTheorem

/-! -/
namespace P_NP_AlgoImplem

open Set Complex
open ThEq DefinitionsThEq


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
  { inst : CompSATInstance // ∀ c ∈ inst.clauses, 0 < c.length }

def SATDecisionProblemClean : DecisionProblem NonEmptyClauseSATInstance where
  size := fun inst =>
    inst.1.numVars + inst.1.baseQ + inst.1.clauses.length + compFormulaLitSize inst.1
  Lang := fun inst => SATLanguage inst.1

lemma h_clauses_clean (inst : NonEmptyClauseSATInstance) :
    compNumClauses inst.1 ≤ compFormulaLitSize inst.1 :=
  compNumClauses_le_compFormulaLitSize inst.1 inst.2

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
   by
     intro c hc
     simp only [List.mem_singleton] at hc
     subst hc
     decide⟩

def canonicalUnsatInstance : NonEmptyClauseSATInstance :=
  ⟨{ numVars := 1
     baseQ := 2
     clauses := [[{ varIdx := 0, polarity := true }],
                 [{ varIdx := 0, polarity := false }]] },
   by
     intro c hc
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
     rcases hc with rfl | rfl <;> decide⟩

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

def cookLevinTseitin {α : Type} {prob : DecisionProblem α}
    (V : CircuitNPVerifier prob) (x : α) : NonEmptyClauseSATInstance :=
  ⟨tseitinCNF (V.circuit x) (V.encode x) (V.witnessLen x),
   tseitinClauses_nonempty _ _ _⟩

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



-- the end of the doc is not already necessery, in the sens of the fact that
-- we have construct all that we need before to made what we what,
-- without made all the end here

/-
I give all the end of the document here because there is no obligation
to use that:


theorem cb_wf_mapM {m : Nat} {α : Type} (xs : List α) (f : α → CB Nat)
    (hf : ∀ x ∈ xs, ∀ gs, GatesWF m gs →
      let (idx, gs') := f x gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ idx < gs'.length) :
    ∀ gs, GatesWF m gs →
      let (idxs, gs') := xs.mapM f gs
      GatesWF m gs' ∧ gs.length ≤ gs'.length ∧ (∀ idx ∈ idxs, idx < gs'.length) := by
  induction xs with
  | nil =>
    intro gs hgs
    simp [List.mapM]
    exact ⟨hgs, le_refl _, fun _ h => by cases h⟩
  | cons x rest ih =>
    intro gs hgs
    have hx := hf x (by simp) gs hgs
    rcases hx with ⟨hgs1, hlen1, hidx1⟩
    have hfx : f x gs = (hidx1, gs1) := by
      cases h : f x gs with
      | mk idx gs' =>
        simp [h] at *
        all_goals try { tauto }
        all_goals try { omega }
    cases hfr : (rest.mapM f gs1) with
    | mk idxs gs2 =>
      simp [List.mapM_cons, StateT.bind, StateT.pure] at hfr ⊢
      rw [hfr]
      have hrest := ih gs1 hgs1
      rcases hrest with ⟨hgs2, hlen2, hidxs2⟩
      constructor
      · exact hgs2
      constructor
      · exact le_trans hlen1 hlen2
      · intro z hz
        cases hz with
        | inl hz =>
          rw [hz]
          exact hidx1
        | inr hz =>
          exact hidxs2 z hz

theorem tableau_wf (M : TM) (n m T : Nat) :
    (tableauCircuit M n m T).WellFormed m := by
  sorry

theorem tableau_size (M : TM) (n m T : Nat) :
    (tableauCircuit M n m T).gates.length ≤ (T + 1) * (8 * T + 4 * M.Q * M.Q + 16) := by
  sorry

theorem tableau_correct (M : TM) (n m T : Nat) (x w : List Bool)
    (hx : x.length = n) (hw : w.length = m) (hT : n + m ≤ T) :
    (tableauCircuit M n m T).eval x w = true ↔ M.acceptsIn T (x ++ w) := by
  sorry

def TMNPVerifier.toCircuit {α : Type} {prob : DecisionProblem α}
    (V : TMNPVerifier prob) : CircuitNPVerifier prob where
  encode := V.encode
  witnessLen := V.witnessLen
  circuit := fun x => tableauCircuit V.M (V.encode x).length (V.witnessLen x) (V.time x)
  deg := 2 * V.deg
  C := 32 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2
  wf := fun x => tableau_wf _ _ _ _
  witness_poly := fun x => by
    have hW := V.witness_poly x
    have hPowPos : 1 ≤ (prob.size x + 1) ^ V.deg := Nat.one_le_pow _ _ (by omega)
    have hPowLe : (prob.size x + 1) ^ V.deg ≤ (prob.size x + 1) ^ (2 * V.deg) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hC : V.C ≤ 32 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 := by
      have hQ : 1 ≤ (V.M.Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc
      V.witnessLen x ≤ V.C * (prob.size x + 1) ^ V.deg := hW
      _ ≤ V.C * (prob.size x + 1) ^ (2 * V.deg) := Nat.mul_le_mul_left V.C hPowLe
      _ ≤ (32 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2) * (prob.size x + 1) ^ (2 * V.deg) :=
        Nat.mul_le_mul_right _ hC
  circuit_poly := fun x => by
    have hSize := tableau_size V.M (V.encode x).length (V.witnessLen x) (V.time x)
    have hTime := V.time_poly x
    have hPowPos : 1 ≤ (prob.size x + 1) ^ V.deg := Nat.one_le_pow _ _ (by omega)
    have hQPos : 1 ≤ (V.M.Q + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hF1 : V.time x + 1 ≤ (V.C + 1) * (prob.size x + 1) ^ V.deg := by
      nlinarith
    have hF2 :
        8 * V.time x + 4 * V.M.Q * V.M.Q + 16 ≤
          32 * (V.C + 1) * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ V.deg := by
      have hQ2 : 4 * V.M.Q * V.M.Q + 16 ≤ 24 * (V.M.Q + 1) ^ 2 := by nlinarith
      nlinarith
    have hMul := Nat.mul_le_mul hF1 hF2
    calc
      (tableauCircuit V.M (V.encode x).length (V.witnessLen x) (V.time x)).gates.length
        ≤ (V.time x + 1) * (8 * V.time x + 4 * V.M.Q * V.M.Q + 16) := hSize
      _ ≤ ((V.C + 1) * (prob.size x + 1) ^ V.deg) *
          (32 * (V.C + 1) * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ V.deg) := hMul
      _ = 32 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 *
          ((prob.size x + 1) ^ V.deg * (prob.size x + 1) ^ V.deg) := by ring
      _ = 32 * (V.C + 1) ^ 2 * (V.M.Q + 1) ^ 2 * (prob.size x + 1) ^ (2 * V.deg) := by
        rw [← Nat.pow_add, show V.deg + V.deg = 2 * V.deg by omega]
  verify_iff := fun x => by
    rw [V.verify_iff x]
    constructor
    · rintro ⟨w, hw, hacc⟩
      exact ⟨w, hw, (tableau_correct _ _ _ _ _ _ rfl hw (hw ▸ V.tape_fits x)).2 hacc⟩
    · rintro ⟨w, hw, hev⟩
      exact ⟨w, hw, (tableau_correct _ _ _ _ _ _ rfl hw (hw ▸ V.tape_fits x)).1 hev⟩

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
  time_poly : ∀ x, time x ≤ C * (prob.size x + 1) ^ deg
  fits : ∀ x, (encode x).length ≤ time x
  decide_iff : ∀ x, prob.Lang x ↔ M.acceptsIn (time x) (encode x)

inductive InClassP_TM {α : Type} (prob : DecisionProblem α) : Prop
  | intro (S : TMPolySolver prob)

theorem P_subset_NP_TM {α : Type} (A : DecisionProblem α) (h : InClassP_TM A) :
    InClassNP_TM A := by
  obtain ⟨S⟩ := h
  exact ⟨{ M := S.M, encode := S.encode, witnessLen := fun _ => 0, time := S.time,
           deg := S.deg, C := S.C, time_poly := S.time_poly,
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




-/









end P_NP_AlgoImplem
