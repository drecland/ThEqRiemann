import mathlib


/-! -/
namespace P_NP_AlgoImplem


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







end P_NP_AlgoImplem
