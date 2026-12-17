import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkDegrees
import ProximityPrize.SubmissionLower.R6960ThirdPole
import ArkLib.ToMathlib.RingTheory.MvPolynomial.Bidegree
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
Zero seed Jacobian in the middle band, by finite separation.
Use ordinary derivatives, with no change of the seeds at any mark.
The two partials of B/A have numerators Wᵢ.  The partials of
the next ordinary derivative have numerators Jᵢ.  We use their
cleared determinant, which does not include the harmless factor 1/2.
-/
namespace Koala6980.Part36
noncomputable section
open Polynomial Finset
open K1 (I K p)
open K1_14 (FX L Jet Seeds Equation atX liftPoly seedEmbedding jetAt graphEval)
open Research6966
open Research6966.NonlinearMarkRows (evaluate coeffRow)
open scoped Classical Differential BigOperators
attribute [local instance] Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

abbrev Diff:=Derivation ℤ Equation Equation
abbrev scalarC (a:FX):Equation:=C (MvPolynomial.C a)
abbrev seedX (i:Fin 2):Equation:=C (MvPolynomial.X i)

/- The integer actions inherited from the coefficient rings need not
reduce to the ones used by Differential. Use additivity at this boundary. -/
private def linearOverInt {M N:Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f:M →+ N):M →ₗ[ℤ] N where
  toFun:=f
  map_add' :=f.map_add
  map_smul' :=by
    intro z x
    have h:=f.map_zsmul z x
    -- Work on the equality from additivity so both actions come from the given modules.
    rw [← Int.cast_smul_eq_zsmul (R:=ℤ),← Int.cast_smul_eq_zsmul (R:=ℤ)] at h
    simp only [Int.cast_id] at h
    exact h

private def bundle (f:Equation →+ Equation)
    (mul: ∀ x y,f (x*y) = x * f y + y * f x):Diff where
  toLinearMap:= @linearOverInt Equation Equation inferInstance inferInstance (_) (_) f
  map_one_eq_zero' :=by
    change f 1 = 0
    have h:=mul 1 1
    rw [one_mul,one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  leibniz' :=mul

@[instance_reducible] private def asDifferential {R:Type*} [CommRing R] (f:R →+ R)
    (mul: ∀ x y,f (x*y) = x * f y + y * f x):Differential R where
  deriv:=Derivation.mk' f.toIntLinearMap mul

@[instance_reducible] private def seedDiff (i:Fin 2):Differential Seeds:=
  let D:=MvPolynomial.pderiv (R:=FX) i
  asDifferential D.toLinearMap.toAddMonoidHom (fun x y => D.leibniz x y)

private def coeffAdd {R:Type*} [CommRing R] [Differential R] :
    Polynomial R →+ Polynomial R:=
  Differential.mapCoeffs.toLinearMap.toAddMonoidHom

private theorem coeffAdd_mul {R:Type*} [CommRing R] [Differential R] (P Q:Polynomial R) :
    coeffAdd (P*Q) = P * coeffAdd Q + Q * coeffAdd P:=by
  change Differential.mapCoeffs (P*Q) = P * Differential.mapCoeffs Q + Q * Differential.mapCoeffs P
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]

def seedD (i:Fin 2):Diff:=
  letI:=seedDiff i
  bundle coeffAdd coeffAdd_mul

theorem seedD_coeff (i:Fin 2) (P:Equation) (n:ℕ) :
    (seedD i P).coeff n = MvPolynomial.pderiv i (P.coeff n):=by
  let _:Differential Seeds:=seedDiff i
  change (Differential.mapCoeffs P).coeff n = Differential.deriv (P.coeff n)
  rw [Differential.coeff_mapCoeffs]

private theorem poly_eq {R:Type*} [Semiring R] {P Q:Polynomial R}
    (h: ∀ n,P.coeff n = Q.coeff n):P = Q:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  exact h

private theorem seedD_C (i:Fin 2) (s:Seeds) :
    seedD i (C s) = C (MvPolynomial.pderiv i s):=by
  apply poly_eq
  intro n
  rw [seedD_coeff,coeff_C,coeff_C]
  split <;> simp

private theorem seedD_X (i:Fin 2):seedD i Polynomial.X = 0:=by
  apply poly_eq
  intro n
  rw [seedD_coeff,coeff_X,coeff_zero]
  split <;> simp

private theorem deriv_times_nat {R:Type*} [CommRing R] [Differential R] (x:R) (n:ℕ) :
    Differential.deriv (x * (n:R)) = Differential.deriv x * (n:R):=by
  rw [Derivation.leibniz,(Differential.deriv (R:=R)).map_natCast,
    smul_zero,zero_add,smul_eq_mul,mul_comm]

private theorem seedD_phys (i:Fin 2) (P:Equation) :
    seedD i (Differential.mapCoeffs P) = Differential.mapCoeffs (seedD i P):=by
  apply poly_eq
  intro n
  apply MvPolynomial.ext
  intro e
  simp only [seedD_coeff,Differential.coeff_mapCoeffs,MvPolynomial.coeff_pderiv,
    GenericPhysicalCentre.deriv_coeff,← Nat.cast_succ,deriv_times_nat]

private theorem seedD_ord (i:Fin 2) (P:Equation) :
    seedD i P.derivative = (seedD i P).derivative:=by
  apply poly_eq
  intro n
  rw [seedD_coeff,coeff_derivative,coeff_derivative,seedD_coeff,← Nat.cast_succ,
    Derivation.leibniz,(MvPolynomial.pderiv (R:=FX) i).map_natCast,
    smul_zero,zero_add,smul_eq_mul,mul_comm]

def flow (A B P:Equation):Equation:=
  A * Differential.mapCoeffs P + B * P.derivative

private theorem flow_mul (A B P Q:Equation) :
    flow A B (P*Q) = P * flow A B Q + Q * flow A B P:=by
  simp only [flow,Derivation.leibniz,smul_eq_mul,derivative_mul]
  ring

def part (A:Equation) (i:Fin 2) (k:ℕ) (P:Equation):Equation:=
  A * seedD i P - (k:Equation) * P * seedD i A

def advance (A B:Equation) (k:ℕ) (P:Equation):Equation:=
  A * flow A B P - (k:Equation) * P * flow A B A

/-- Numerator of the determinant for B/A and its ordinary total derivative.
The common denominator is A^6. -/
def jacNum (A B:Equation):Equation:=
  part A 0 1 B * part A 1 3 (advance A B 1 B) -
  part A 1 1 B * part A 0 3 (advance A B 1 B)

private theorem commute (A B:Equation) (i:Fin 2) (P:Equation) :
    A * seedD i (flow A B P) =
      A * flow A B (seedD i P) + seedD i A * flow A B P + part A i 1 B * P.derivative:=by
  simp only [flow,part,map_add,Derivation.leibniz,smul_eq_mul,seedD_phys,seedD_ord,
    Nat.cast_one]
  ring

private theorem coeff_nat {R:Type*} [CommRing R] [Differential R] (n:ℕ) :
    Differential.mapCoeffs (n:Polynomial R) = 0:=by
  apply poly_eq
  intro j
  rw [← map_natCast (C:R →+* Polynomial R),Differential.coeff_mapCoeffs,coeff_C,coeff_zero]
  split
  · exact (Differential.deriv (R:=R)).map_natCast n
  · exact map_zero _

private theorem next_part (A B:Equation) (i:Fin 2) (k:ℕ) (P:Equation) :
    part A i (k+2) (advance A B k P) =
      A * flow A B (part A i k P) -
      ((k:Equation)+1) * part A i k P * flow A B A +
      part A i 1 B * (A * P.derivative - (k:Equation) * P * A.derivative):=by
  have sub (F H:Equation):flow A B (F-H) = flow A B F - flow A B H:=by
    simp only [flow,map_sub]
    ring
  have konst:flow A B (k:Equation) = 0:=by
    have h:Differential.mapCoeffs (k:Equation) = 0:=coeff_nat k
    have h' :derivative (k:Equation) = 0:=by
      rw [← map_natCast (C:Seeds →+* Equation),derivative_C]
    rw [flow,h,h',mul_zero,mul_zero,add_zero]
  have cp:=commute A B i P
  have ca:=commute A B i A
  unfold part at cp ca ⊢
  unfold advance
  rw [sub]
  simp only [flow_mul,konst,map_sub,Derivation.leibniz,(seedD i).map_natCast,
    smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  linear_combination A * cp - (k:Equation) * P * ca

/-- A pivot may be absent. When both first partials vanish use an
unweighted seed derivative. No separability argument is required. -/
private theorem pivot {A B:Equation} (ha:A ≠ 0) (hj:jacNum A B = 0) :
    ∃ (i j:Fin 2) (v u:Equation),i ≠ j ∧ v ≠ 0 ∧
      v * part A j 1 B = u * part A i 1 B ∧
      v * flow A B u = u * flow A B v:=by
  have cross:part A 0 1 B * flow A B (part A 1 1 B) =
      part A 1 1 B * flow A B (part A 0 1 B):=by
    apply mul_left_cancel₀ ha
    unfold jacNum at hj
    rw [show 3 = 1+2 by decide,next_part,next_part] at hj
    linear_combination hj
  by_cases h:part A 0 1 B = 0
  · by_cases h' :part A 1 1 B = 0
    · exact ⟨0,1,1,0,by decide,one_ne_zero,by rw [h',mul_zero,zero_mul],
        by simp [flow]⟩
    · exact ⟨1,0,part A 1 1 B,part A 0 1 B,by decide,h',mul_comm ..,cross.symm⟩
  · exact ⟨0,1,part A 0 1 B,part A 1 1 B,by decide,h,mul_comm ..,cross⟩

private theorem propagate {A B v u:Equation} {i j:Fin 2} (hv:v ≠ 0)
    (base:v * part A j 1 B = u * part A i 1 B)
    (cross:v * flow A B u = u * flow A B v)
    (n:ℕ) :
    v * part A j (2*n+1) (QuadraticWeight.numerator A B n) =
      u * part A i (2*n+1) (QuadraticWeight.numerator A B n):=by
  induction n with
  | zero => simpa [QuadraticWeight.numerator] using base
  | succ n ih =>
    let P:=QuadraticWeight.numerator A B n
    let k:=2*n+1
    change v * part A j k P = u * part A i k P at ih
    have diff:=congrArg (flow A B) ih
    rw [flow_mul,flow_mul] at diff
    have rel:v * flow A B (part A j k P) = u * flow A B (part A i k P):=by
      apply mul_left_cancel₀ hv
      linear_combination v * diff + part A i k P * cross - flow A B v * ih
    rw [show 2*(n+1)+1 = k+2 by dsimp only [k]; omega]
    change v * part A j (k+2) (advance A B k P) = u * part A i (k+2) (advance A B k P)
    rw [next_part,next_part]
    linear_combination A * rel - ((k:Equation)+1) * flow A B A * ih +
      (A * P.derivative - (k:Equation) * P * A.derivative) * base

/-- Polynomial analogue of being constant along the transverse direction
after division by A^k. -/
def FlatRow (D:Diff) (A:Equation) (k:ℕ) (P:Equation):Prop:=
  A * D P = (k:Equation) * P * D A

private theorem FlatRow.mul {D:Diff} {A P Q:Equation} {k l:ℕ}
    (h:FlatRow D A k P) (h' :FlatRow D A l Q):FlatRow D A (k+l) (P*Q):=by
  unfold FlatRow at *
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add]
  linear_combination Q * h + P * h'

private theorem flat_pow (D:Diff) (A:Equation) (k:ℕ):FlatRow D A k (A^k):=by
  induction k with
  | zero => simp [FlatRow]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (show FlatRow D A 1 A by simp [FlatRow])

private theorem flat_coeff {A B:Equation} (D:Diff) (hX:D Polynomial.X = 0)
    (hnum: ∀ n,FlatRow D A (2*n+1) (QuadraticWeight.numerator A B n))
    (d j:ℕ) (le:j ≤ d):FlatRow D A (2*d-1) (coeffRow A B d j):=by
  cases j with
  | zero =>
    have h:FlatRow D A 0 Polynomial.X:=by simp [FlatRow,hX]
    simpa only [coeffRow,zero_add] using h.mul (flat_pow D A (2*d-1))
  | succ j =>
    have add:2*j+1+(2*d-1-(2*j+1)) = 2*d-1:=by omega
    simpa only [coeffRow,add] using (hnum j).mul (flat_pow D A (2*d-1-(2*j+1)))

private theorem flat_finset {ι:Type*} {D:Diff} {A:Equation} {k:ℕ}
    (S:Finset ι) (w:ι → Equation) (hw: ∀ i ∈ S,FlatRow D A k (w i)) :
    FlatRow D A k (∑ i ∈ S,w i):=by
  unfold FlatRow at *
  rw [map_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl hw

private theorem FlatRow.sub {D:Diff} {A P Q:Equation} {k:ℕ}
    (hp:FlatRow D A k P) (hq:FlatRow D A k Q):FlatRow D A k (P-Q):=by
  unfold FlatRow at *
  rw [map_sub]
  linear_combination hp - hq

private def transverse (v u:Equation) (i j:Fin 2):Diff:=
  let f:Equation →+ Equation:=
    { toFun:=fun P => v * seedD j P - u * seedD i P
      map_zero' :=by simp
      map_add' :=by
        intro P Q
        simp only [map_add]
        ring }
  bundle f (by
    intro P Q
    change v * seedD j (P*Q) - u * seedD i (P*Q) =
      P * (v * seedD j Q - u * seedD i Q) + Q * (v * seedD j P - u * seedD i P)
    simp only [Derivation.leibniz,smul_eq_mul]
    ring)

private theorem transverse_apply (v u:Equation) (i j:Fin 2) (P:Equation) :
    transverse v u i j P = v * seedD j P - u * seedD i P:=rfl

/-- All Taylor rows use one common weight. The seed moved by D is
the same for every order and every physical test. -/
theorem jacobian_rows {A B:Equation} (ha:A ≠ 0) (hj:jacNum A B = 0) :
    ∃ (D:Diff) (j:Fin 2),D (seedX j) ≠ 0 ∧ (∀ c,D (scalarC c) = 0) ∧
      ∀ (d:ℕ) (x y z:FX),FlatRow D A (2*d-1) (NonlinearMarkRows.node A B d x y z):=by
  obtain ⟨i,j,v,u,ne,hv,base,cross⟩:=pivot ha hj
  let D:=transverse v u i j
  have act (P:Equation):D P = v * seedD j P - u * seedD i P:=
    transverse_apply v u i j P
  have const (c:FX):D (scalarC c) = 0:=by
    simp [act,scalarC,seedD_C]
  refine ⟨D,j,?_,const,?_⟩
  · rw [act,seedX,seedD_C,seedD_C,MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne ne.symm,map_one,map_zero,mul_one,mul_zero]
    exact fun h => hv (sub_eq_zero.mp h)
  have hX:D Polynomial.X = 0:=by simp [act,seedD_X]
  have num (n:ℕ):FlatRow D A (2*n+1) (QuadraticWeight.numerator A B n):=by
    have h:=propagate hv base cross n
    unfold part at h
    unfold FlatRow
    rw [act,act]
    linear_combination h
  intro d x y z
  have cst (c:FX):FlatRow D A 0 (scalarC c):=by simp [FlatRow,const]
  have term (n:ℕ) (hn:n ∈ range (d+1)):FlatRow D A (2*d-1)
      (scalarC ((y-x)^n / (n.factorial:FX)) * coeffRow A B d n):=by
    simpa only [zero_add] using (cst ((y-x)^n / (n.factorial:FX))).mul
      (flat_coeff D hX num d n (Nat.le_of_lt_succ (mem_range.mp hn)))
  have last:FlatRow D A (2*d-1) (scalarC z * A^(2*d-1)):=by
    simpa only [zero_add] using (cst z).mul (flat_pow D A (2*d-1))
  exact (flat_finset (range (d+1))
    (fun n => scalarC ((y-x)^n / (n.factorial:FX)) * coeffRow A B d n) term).sub last


private theorem cast_ne {n:ℕ} (hn:0 < n) (small:n < p): (n:FX) ≠ 0:=by
  let _:CharP FX p:=charP_of_injective_ringHom seedEmbedding.injective p
  intro eq
  exact (not_le_of_gt small) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff FX p n).mp eq))

private theorem flat_sum {ι:Type*} [Fintype ι] {D:Diff} {A:Equation} {k:ℕ}
    (w:ι → Equation) (hw: ∀ i,FlatRow D A k (w i)) :
    FlatRow D A k (∑ i,w i):=by
  exact flat_finset univ w (fun i _ => hw i)

private def weightedDiff (D:Diff) (A:Equation) (k:ℕ):Equation →+ Equation where
  toFun P:=A * D P - (k:Equation) * P * D A
  map_zero' :=by simp
  map_add' :=by
    intro P Q
    simp only [map_add]
    ring

private theorem deriv_succ_pow (D:Diff) (c:Equation) (n:ℕ) :
    D (c^(n+1)) = ((n+1:ℕ):Equation) * (c^n * D c):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have cast: ((n+1+1:ℕ):Equation) = ((n+1:ℕ):Equation) + 1:=
      Nat.cast_succ (n+1)
    rw [pow_succ c (n+1),D.leibniz,smul_eq_mul,smul_eq_mul,ih,pow_succ c n]
    rw [cast]
    ring

/-- Strip off one power of a transverse seed. The numerator and the
weight term cancel, even when individual evaluations of D c vanish. -/
private theorem strip {A c:Equation} {k:ℕ} (D:Diff)
    (ha:A ≠ 0) (hc:D c ≠ 0) {m:ℕ} (hm:m < p)
    (w:Fin (m+1) → Equation) (flat: ∀ i,FlatRow D A k (w i))
    (zero: ∑ i:Fin (m+1),c^i.val * w i = 0): ∀ i,w i = 0:=by
  induction m with
  | zero =>
    intro i
    rw [Fin.eq_zero i]
    simpa using zero
  | succ m ih =>
    let v (i:Fin (m+1)):Equation:= ((i.val+1:ℕ):Equation) * w i.succ
    have vf (i):FlatRow D A k (v i):=by
      have cf:FlatRow D A 0 ((i.val+1:ℕ):Equation):=by
        simp [FlatRow,D.map_natCast]
      simpa only [zero_add] using cf.mul (flat i.succ)
    have diff: ∑ i:Fin (m+2),(A * D (c^i.val * w i) -
        (k:Equation) * (c^i.val * w i) * D A) = 0:=by
      have h:=congrArg (weightedDiff D A k) zero
      rw [map_sum,map_zero] at h
      exact h
    rw [Fin.sum_univ_succ] at diff
    have vzero: ∑ i:Fin (m+1),c^i.val * v i = 0:=by
      apply mul_left_cancel₀ (mul_ne_zero ha hc)
      rw [mul_zero,Finset.mul_sum]
      have head:A * D (c^(0:Fin (m+2)).val * w 0) -
          (k:Equation) * (c^(0:Fin (m+2)).val * w 0) * D A = 0:=by
        simpa only [Fin.val_zero,pow_zero,one_mul,sub_eq_zero] using
          (show A * D (w 0) = _ from flat 0)
      rw [head,zero_add] at diff
      refine Eq.trans (Finset.sum_congr rfl ?_) diff
      intro i _
      have h:=flat i.succ
      unfold FlatRow at h
      rw [Fin.val_succ,D.leibniz,smul_eq_mul,smul_eq_mul,deriv_succ_pow]
      dsimp only [v]
      linear_combination -(c^(i.val+1)) * h
    have all:=ih (Nat.lt_of_succ_lt hm) v vf vzero
    have tail (i:Fin (m+1)):w i.succ = 0:=by
      have small:i.val+1 < p:=lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) hm
      have nz: ((i.val+1:ℕ):Equation) ≠ 0:=by
        have h:= (map_ne_zero_iff (C.comp (MvPolynomial.C:FX →+* Seeds))
          (C_injective.comp (MvPolynomial.C_injective (σ:=Fin 2) (R:=FX)))).mpr
            (cast_ne (Nat.succ_pos i.val) small)
        simpa only [map_natCast] using h
      exact (mul_eq_zero.mp (all i)).resolve_left nz
    have first:w 0 = 0:=by
      rw [Fin.sum_univ_succ] at zero
      simpa [tail] using zero
    exact fun i => Fin.cases first tail i

def Box (b s:ℕ) (P:Equation):Prop:=
  P.natDegree ≤ b ∧ ∀ n,(P.coeff n).totalDegree ≤ s

private theorem Box.mul {b s b' s' :ℕ} {P Q:Equation}
    (hp:Box b s P) (hq:Box b' s' Q):Box (b+b') (s+s') (P*Q):=by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),?_⟩
  intro n
  rw [coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij _
  exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (hp.2 ij.1) (hq.2 ij.2))

private theorem Box.one:Box 0 0 1:=by
  refine ⟨by simp,fun i => ?_⟩
  rw [coeff_one]
  split <;> simp

private theorem seed_box (i:Fin 2) (n:ℕ):Box 0 n ((seedX i)^n):=by
  induction n with
  | zero => rw [pow_zero]; exact Box.one
  | succ n ih =>
    have x:Box 0 1 (seedX i):=by
      refine ⟨by simp [seedX],fun m => ?_⟩
      rw [seedX,coeff_C]
      split <;> simp
    rw [pow_succ]
    exact ih.mul x

private theorem Box.mem {b s:ℕ} {P:Equation} (hp:Box b s P) :
    (MvPolynomial.optionEquivLeft FX (Fin 2)).symm P ∈
      MvPolynomial.restrictBidegree (Fin 2) FX b s:=by
  apply MvPolynomial.mem_restrictBidegree.mpr
  intro m hm
  have nz: (P.coeff (m none)).coeff m.some ≠ 0:=by
    have h:=MvPolynomial.optionEquivLeft_coeff_some_coeff_none FX (Fin 2) m
      ((MvPolynomial.optionEquivLeft FX (Fin 2)).symm P)
    simpa only [AlgEquiv.apply_symm_apply] using h.trans_ne (MvPolynomial.mem_support_iff.mp hm)
  have hy:P.coeff (m none) ≠ 0:=fun h => nz (by simp [h])
  exact ⟨(le_natDegree_of_ne_zero hy).trans hp.1,
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr nz)).trans (hp.2 _)⟩

private theorem rank_bound {ι:Type*} [Fintype ι] {F:Type*} [Field F] (b s:ℕ)
    (v:ι → MvPolynomial.restrictBidegree (Fin 2) F b (2*s))
    (ind: ∀ f:ι → F,∑ i,f i • v i = 0 → ∀ i,f i = 0) :
    Fintype.card ι ≤ (b+1)*(2*s+2).choose 2:=by
  have independent:LinearIndependent F v:=
    (Fintype.linearIndependent_iff (R:=F) (v:=v)).mpr ind
  simpa only [MvPolynomial.finrank_restrictBidegree,Nat.card_eq_fintype_card,
    Fintype.card_fin] using independent.fintype_card_le_finrank

/-- A family of diagonal separators of common weight has only two
effective dimensions, with a finite, explicit characteristic guard. -/
theorem separation_rank {ι:Type*} [Fintype ι] {b s k:ℕ} {A:Equation}
    (ha:A ≠ 0) (hs:s < p) (D:Diff) (j:Fin 2) (hj:D (seedX j) ≠ 0)
    (const: ∀ a,D (scalarC a) = 0)
    (Q:ι → Equation) (box: ∀ x,Box b s (Q x)) (flat: ∀ x,FlatRow D A k (Q x))
    (ev:ι → Equation →+* FX) (sc: ∀ x a,ev x (scalarC a) = a)
    (diag: ∀ x,ev x (Q x) ≠ 0) (off: ∀ x y,x ≠ y → ev x (Q y) = 0) :
    Fintype.card ι ≤ (b+1)*(2*s+1):=by
  let E:=MvPolynomial.optionEquivLeft FX (Fin 2)
  let V:=MvPolynomial.restrictBidegree (Fin 2) FX b (2*s)
  let cols (ix:Fin (s+1) × ι):V:=
    ⟨E.symm ((seedX j)^ix.1.val * Q ix.2),by
      have h:= (seed_box j ix.1.val).mul (box ix.2)
      exact MvPolynomial.mem_restrictBidegree_mono h.mem (by omega)
        (by have:=ix.1.isLt; omega)⟩
  let readCol:V →ₗ[FX] Equation:=E.toLinearMap.comp V.subtype
  have read (a:FX) (ix:Fin (s+1) × ι):readCol (a • cols ix) =
      scalarC a * ((seedX j)^ix.1.val * Q ix.2):=by
    change E (a • E.symm ((seedX j)^ix.1.val * Q ix.2)) = _
    rw [MvPolynomial.smul_eq_C_mul,map_mul,AlgEquiv.apply_symm_apply,
      show E (MvPolynomial.C a) = scalarC a from MvPolynomial.optionEquivLeft_C FX _ _]
  have dim:Fintype.card (Fin (s+1) × ι) ≤ (b+1)*(2*s+2).choose 2:=by
    refine rank_bound (F:=FX) b s cols ?_
    intro f hf ix
    let w (i:Fin (s+1)):= ∑ x,scalarC (f (i,x)) * Q x
    have wf (i):FlatRow D A k (w i):=by
      apply flat_sum
      intro x
      have hc:FlatRow D A 0 (scalarC (f (i,x))):=by simp [FlatRow,const]
      simpa only [zero_add] using hc.mul (flat x)
    have zero: ∑ i:Fin (s+1),(seedX j)^i.val * w i = 0:=by
      have h:=congrArg readCol hf
      simp only [map_sum,map_zero,read,Fintype.sum_prod_type] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro i _
      dsimp only [w]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    obtain ⟨i,x⟩:=ix
    have hw:=strip D ha hj hs w wf zero i
    have h:=congrArg (ev x) hw
    unfold w at h
    rw [map_sum,map_zero,Finset.sum_eq_single x] at h
    · rw [map_mul,sc] at h
      exact (mul_eq_zero.mp h).resolve_right (diag x)
    · intro y _ ne
      rw [map_mul,off x y ne.symm,mul_zero]
    · simp
  rw [Fintype.card_prod,Fintype.card_fin] at dim
  have ch: (2*s+2).choose 2 = (s+1)*(2*s+1):=by
    have h:=Nat.choose_succ_right_eq (2*s+2) 1
    rw [Nat.choose_one_right,show 2*s+2-1 = 2*s+1 by omega] at h
    nlinarith only [h]
  rw [ch,mul_left_comm (b+1)] at dim
  exact Nat.le_of_mul_le_mul_left dim (Nat.succ_pos _)


/-- Looking only at sites missed by x is essential. On that set every
other scalar has at least 45373 hits, even if it shares 134133 with x. -/
private theorem shrink {ι:Type*} (hits:ι → Finset I) (x:ι) (S:Finset ι)
    (hn:S.Nonempty) (enough:179506 ≤ (hits x).card)
    (different: ∀ y ∈ S,45373 ≤ (hits y \ hits x).card) :
    ∃ i ∉ hits x,82638 * (S.filter (fun y => i ∉ hits y)).card ≤ 37265 * S.card:=by
  let M:= (hits x)ᶜ
  have size:M.card ≤ 82638:=by
    dsimp only [M]
    rw [card_compl,show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
    omega
  have lower (y) (hy:y ∈ S):45373 ≤ (M.filter (fun i => i ∈ hits y)).card:=by
    apply (different y hy).trans
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_compl.mpr (mem_sdiff.mp hi).2,(mem_sdiff.mp hi).1⟩
  have nonempty:M.Nonempty:=by
    obtain ⟨y,hy⟩:=hn
    apply card_pos.mp
    exact lt_of_lt_of_le (by decide:0 < 45373)
      ((lower y hy).trans (card_le_card (filter_subset _ _)))
  let vote (i:I):= (S.filter (fun y => i ∈ hits y)).card
  have total:S.card * 45373 ≤ ∑ i ∈ M,vote i:=by
    calc
      _ = ∑ _y ∈ S,45373:=by simp
      _ ≤ ∑ y ∈ S,(M.filter (fun i => i ∈ hits y)).card:=sum_le_sum lower
      _ = _:=by simp only [vote,card_filter]; rw [sum_comm]
  have popular: ∃ i ∈ M,S.card * 45373 ≤ 82638 * vote i:=by
    by_contra! h
    have bad:=Finset.sum_lt_sum_of_nonempty nonempty h
    rw [← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at bad
    exact (not_lt_of_ge ((Nat.mul_le_mul_right _ size).trans
      (Nat.mul_le_mul_left 82638 total))) bad
  obtain ⟨i,hi,large⟩:=popular
  refine ⟨i,mem_compl.mp hi,?_⟩
  have split:=S.card_filter_add_card_filter_not (fun y => i ∈ hits y)
  dsimp only [vote] at large
  omega

private theorem isolate {ι:Type*} (hits:ι → Finset I)
    (x:ι) (enough:179506 ≤ (hits x).card) (ev:ι → Equation →+* FX)
    {D:Diff} {A:Equation} {b s k:ℕ} (test:I → Equation)
    (box: ∀ i,Box b s (test i)) (flat: ∀ i,FlatRow D A k (test i))
    (detect: ∀ y i,ev y (test i) = 0 ↔ i ∈ hits y)
    (pad:Equation) (padBox:Box b s pad) (padFlat:FlatRow D A k pad)
    (unit:ev x pad ≠ 0)
    (n:ℕ) (S:Finset ι) (different: ∀ y ∈ S,45373 ≤ (hits y \ hits x).card)
    (small:S.card * 37265^n < 82638^n) :
    ∃ Q,Box (n*b) (n*s) Q ∧ FlatRow D A (n*k) Q ∧
      ev x Q ≠ 0 ∧ ∀ y ∈ S,ev y Q = 0:=by
  induction n generalizing S with
  | zero =>
    have empty:S = ∅ :=by
      rw [pow_zero,pow_zero,mul_one] at small
      exact card_eq_zero.mp (by omega)
    refine ⟨1,by simpa only [zero_mul] using Box.one,by simp [FlatRow],by simp,?_⟩
    simp [empty]
  | succ n ih =>
    have chooseStep :
        ∃ (P:Equation) (T:Finset ι),Box b s P ∧ FlatRow D A k P ∧ ev x P ≠ 0 ∧
          T ⊆ S ∧ 82638 * T.card ≤ 37265 * S.card ∧
          ∀ y ∈ S,y ∉ T → ev y P = 0:=by
      rcases S.eq_empty_or_nonempty with rfl | hs
      · exact ⟨pad,∅,padBox,padFlat,unit,Subset.rfl,by simp,by simp⟩
      obtain ⟨i,hi,hsize⟩:=shrink hits x S hs enough different
      exact ⟨test i,S.filter (fun y => i ∉ hits y),box i,flat i,
        fun h => hi ((detect x i).mp h),filter_subset _ _,hsize,fun y hy h =>
          (detect y i).mpr (by by_contra no; exact h (mem_filter.mpr ⟨hy,no⟩))⟩
    obtain ⟨P,T,bp,fp,up,sub,scale,rest⟩:=chooseStep
    have tin:T.card * 37265^n < 82638^n:=by
      exact Nat.lt_of_mul_lt_mul_left (calc
        82638 * (T.card * 37265^n) = (82638 * T.card) * 37265^n:=by ring
        _ ≤ (37265 * S.card) * 37265^n:=Nat.mul_le_mul_right _ scale
        _ = S.card * 37265^(n+1):=by ring
        _ < 82638^(n+1):=small
        _ = 82638 * 82638^n:=pow_succ' _ _)
    obtain ⟨Q,bq,fq,uq,kill⟩:=ih T (fun y hy => different y (sub hy)) tin
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    refine ⟨Q*P,bq.mul bp,fq.mul fp,by rw [map_mul]; exact mul_ne_zero uq up,?_⟩
    intro y hy
    rw [map_mul]
    by_cases mem:y ∈ T
    · rw [kill y mem,zero_mul]
    · rw [rest y hy mem,mul_zero]

def regularFee (r s:ℕ):ℕ:=
  (50*(268265*r+1)+1) * (2*(50*(268265*s))+1)

theorem price_room {r s:ℕ} (hr:r ≤ 6) (hs:s ≤ 55) :
    50*(268265*s) < p ∧ regularFee r s * 37265^50 < 82638^50:=by
  have cap:regularFee r s ≤ regularFee 6 55:=by
    unfold regularFee
    exact Nat.mul_le_mul (by omega) (by omega)
  constructor
  · exact lt_of_le_of_lt (show 50*(268265*s) ≤ 50*(268265*55) by omega) (by decide)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) (by decide)

/-- A finite substitute for a Hilbert polynomial estimate. It suffices
to separate a subset of size one greater than the proposed bound. -/
theorem finite_count {r s:ℕ} (hr:r ≤ 6) (hs:s ≤ 55)
    (T:Finset K) (hits:K → Finset I) (ev:K → Equation →+* FX)
    (sc: ∀ x a,ev x (scalarC a) = a)
    (enough: ∀ x ∈ T,179506 ≤ (hits x).card)
    (different: ∀ x ∈ T,∀ y ∈ T,y ≠ x → 45373 ≤ (hits y \ hits x).card)
    {A:Equation} (ha:A ≠ 0) (D:Diff) (j:Fin 2) (hj:D (seedX j) ≠ 0)
    (const: ∀ a,D (scalarC a) = 0)
    (test:I → Equation) (box: ∀ i,Box (268265*r+1) (268265*s) (test i))
    (flat: ∀ i,FlatRow D A 268265 (test i))
    (detect: ∀ x ∈ T,∀ i,ev x (test i) = 0 ↔ i ∈ hits x)
    (pad:Equation) (pb:Box (268265*r+1) (268265*s) pad) (pf:FlatRow D A 268265 pad)
    (unit: ∀ x ∈ T,ev x pad ≠ 0):T.card ≤ regularFee r s:=by
  by_contra! h
  obtain ⟨U,sub,size⟩:=Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  have orig (x:U):x.val ∈ T:=sub x.property
  let H (x:U):=hits x.val
  let E (x:U):=ev x.val
  obtain ⟨tame,small⟩:=price_room hr hs
  have sep (x:U): ∃ Q,Box (50*(268265*r+1)) (50*(268265*s)) Q ∧
      FlatRow D A (50*268265) Q ∧ E x Q ≠ 0 ∧ ∀ y ∈ (univ.erase x),E y Q = 0:=by
    apply isolate H x (enough _ (orig x)) E test box flat (fun y => detect _ (orig y))
      pad pb pf (unit _ (orig x)) 50
    · intro y hy
      exact different _ (orig x) _ (orig y) (fun eq => (ne_of_mem_erase hy) (Subtype.ext eq))
    · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,size,Nat.succ_sub_one]
      exact small
  choose Q bq fq diag off using sep
  have count:=separation_rank ha tame D j hj const Q bq fq E (fun x => sc x.val) diag
    (fun x y ne => off y x (mem_erase.mpr ⟨ne,mem_univ _⟩))
  rw [Fintype.card_coe,size] at count
  exact Nat.not_succ_le_self _ count


private theorem Box.pow {r s:ℕ} {A:Equation} (h:Box r s A) (n:ℕ) :
    Box (n*r) (n*s) (A^n):=by
  induction n with
  | zero => simpa only [zero_mul,pow_zero] using Box.one
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

private theorem Box.cap {r s:ℕ} {A:Equation} (h:Box r s A) :
    NonlinearMarkDegrees.cap (fun _ => 1) s A:=by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have bd:= (MvPolynomial.le_totalDegree hm).trans (h.2 i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using bd

private theorem test_box {r s:ℕ} {A B:Equation} (rp:1 ≤ r)
    (a:Box r s A) (b:Box (r+1) s B) (d:ℕ) (x y z:FX) :
    Box ((2*d-1)*r+1) ((2*d-1)*s) (NonlinearMarkRows.node A B d x y z):=by
  refine ⟨NonlinearMarkDegrees.node_ordinate rp a.1 b.1 d x y z,?_⟩
  intro n
  have h:=NonlinearMarkDegrees.node_seeds a.cap b.cap d x y z n
  apply Finset.sup_le
  intro m hm
  have bd:=MvPolynomial.mem_restrictWeightAtMost.mp h m hm
  change m.degree ≤ _
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using bd

private theorem fact_ne {n:ℕ} (h:n < p): (n.factorial:FX) ≠ 0:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (cast_ne (Nat.succ_pos n) h) (ih (Nat.lt_of_succ_lt h))

def seedsAt (t:K):Fin 2 → FX:= ![seedEmbedding t,seedEmbedding t ^ p]
def markEval (t:K) (S:Polynomial K):Equation →+* FX:=
  evaluate (seedsAt t) (atX S)

private theorem fixed_pair (t:K) (n:ℕ) (j:Fin 2) :
    Differential.deriv (![seedEmbedding t,seedEmbedding t ^ n] j) = 0:=by
  fin_cases j
  · change Differential.deriv (algebraMap (Polynomial L) FX (C (algebraMap K L t))) = 0
    rw [GenericPhysicalCentre.physical_poly,derivative_C,map_zero]
  · change Differential.deriv ((algebraMap (Polynomial L) FX (C (algebraMap K L t))) ^ n) = 0
    rw [← map_pow,← map_pow,GenericPhysicalCentre.physical_poly,derivative_C,map_zero]

private theorem fixed_seeds (t:K) (j:Fin 2) :
    Differential.deriv (seedsAt t j) = 0:=
  fixed_pair t p j

private abbrev centre:FX:=algebraMap (Polynomial L) FX Polynomial.X
private abbrev embed (x:K):FX:=algebraMap L FX (algebraMap K L x)
private def siteTest (A B:Equation) (word:I → K) (i:I):Equation:=
  NonlinearMarkRows.node A B 134133 centre (embed (K1.node i)) (embed (word i))

private theorem eval_lift (S:Polynomial K) (x z:K) :
    ((liftPoly S).map (algebraMap L FX)).eval (embed x) = embed z ↔ S.eval x = z:=by
  unfold embed liftPoly
  rw [Polynomial.eval_map_apply,Polynomial.eval_map_apply,
    (algebraMap L FX).injective.eq_iff,(algebraMap K L).injective.eq_iff]

/- Compare the two presentations of evaluation with the order still a variable. -/
private theorem detects_order {t:K} {S:Polynomial K} {A B:Equation}
    (d:ℕ) (small:d < p) (deg:S.natDegree ≤ d)
    (law:markEval t S A * atX S.derivative = markEval t S B)
    (unit:markEval t S A ≠ 0) (x z:K) :
    markEval t S (NonlinearMarkRows.node A B d centre (embed x) (embed z)) = 0 ↔
      S.eval x = z:=by
  have law' :markEval t S A * algebraMap (Polynomial L) FX (liftPoly S).derivative =
      markEval t S B:=by
    rw [liftPoly,derivative_map]
    exact law
  have h:=NonlinearMarkRows.detects (seedsAt t) (fixed_seeds t) A B (liftPoly S)
    d (natDegree_map_le.trans deg) (fun _ le => fact_ne (le.trans_lt small))
    (embed x) (embed z) law' unit
  exact h.trans (eval_lift S x z)

private theorem detects {t:K} {S:Polynomial K} {A B:Equation}
    (deg:S.natDegree ≤ 134133)
    (law:markEval t S A * atX S.derivative = markEval t S B)
    (unit:markEval t S A ≠ 0) (word:I → K) (i:I) :
    markEval t S (siteTest A B word i) = 0 ↔ S.eval (K1.node i) = word i:=
  detects_order 134133 (by decide) deg law unit (K1.node i) (word i)

section Family

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
  {Γ T:Finset K} (F:P1.FamilyAt 179506 M Γ)

def evAt (x:K):=markEval (M.label x) (F.scalar x)
def hitSet (x:K):=univ.filter (fun i:I => (F.scalar x).eval (K1.node i) = M.word i)

private theorem many (x:K) (hx:x ∈ Γ):179506 ≤ (hitSet F x).card:=by
  let mark:=F.mark x hx
  refine mark.bad.agreement.trans (card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩

private theorem degree (height:M.overhead ≤ 3062) (x:K) (hx:x ∈ Γ) :
    (F.scalar x).natDegree ≤ 134133:=by
  rcases (F.mark x hx).scalar_degree with zero | bound
  · simp [zero]
  · change ((F.scalar x).natDegree:ℤ) ≤ 131071 + M.overhead at bound
    omega

private theorem many_private (height:M.overhead ≤ 3062)
    (x:K) (hx:x ∈ Γ) (y:K) (hy:y ∈ Γ) (ne:y ≠ x) :
    45373 ≤ (hitSet F y \ hitSet F x).card:=by
  have nz:F.scalar y - F.scalar x ≠ 0:=sub_ne_zero.mpr fun h => ne (F.distinct hy hx h)
  have bound:=FrobeniusLocator.Strata.root_nodes_card_le K1.node
    ProximityPrize.Benchmark.IRSProfile.domain.injective _ nz (hitSet F y ∩ hitSet F x) (by
      intro i hi
      have a: (F.scalar y).eval (K1.node i) = M.word i:= (mem_filter.mp (mem_inter.mp hi).1).2
      have b: (F.scalar x).eval (K1.node i) = M.word i:= (mem_filter.mp (mem_inter.mp hi).2).2
      rw [eval_sub,a,b,sub_self])
  have common:=bound.trans ((natDegree_sub_le _ _).trans
    (max_le (degree F height y hy) (degree F height x hx)))
  have split:=card_sdiff_add_card_inter (hitSet F y) (hitSet F x)
  have count:=many F y hy
  omega

/-- For the regular part only a nonzero denominator and the differential
law are needed. The parameters may be chosen on any incident subset. -/
theorem regular_count (sub:T ⊆ Γ) (height:M.overhead ≤ 3062)
    {r s:ℕ} (rp:1 ≤ r) (hr:r ≤ 6) (hs:s ≤ 55)
    {A B:Equation} (a:Box r s A) (b:Box (r+1) s B)
    (ha:A ≠ 0) (hj:jacNum A B = 0)
    (law: ∀ x ∈ T,evAt F x A * atX (F.scalar x).derivative = evAt F x B)
    (unit: ∀ x ∈ T,evAt F x A ≠ 0) :
    T.card ≤ regularFee r s:=by
  obtain ⟨D,j,nz,const,rows⟩:=jacobian_rows ha hj
  have pad:=a.pow 268265
  refine finite_count hr hs T (hitSet F) (evAt F)
    (fun x c => by simp [evAt,markEval,evaluate,scalarC])
    (fun x hx => many F x (sub hx))
    (fun x hx y hy => many_private F height x (sub hx) y (sub hy))
    ha D j nz const (siteTest A B M.word)
    (fun i => test_box rp a b 134133 centre (embed (K1.node i)) (embed (M.word i)))
    (fun i => rows 134133 centre (embed (K1.node i)) (embed (M.word i))) ?_
    (A^268265) ⟨pad.1.trans (Nat.le_succ _),pad.2⟩ (flat_pow D A _) ?_
  · intro x hx i
    exact (detects (degree F height x (sub hx)) (law x hx) (unit x hx) M.word i).trans
      (by simp [hitSet])
  · intro x hx
    rw [map_pow]
    exact pow_ne_zero _ (unit x hx)


end Family

/-- A common divisor over the seed fraction field descends, up to a
constant, by primitive normalization. -/
private theorem proper {A B:Equation} (ha:A ≠ 0) (cop:IsRelPrime A B) :
    A.resultant B ≠ 0:=by
  let _:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (σ:=Fin 2)
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Seeds)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds
  let f:=algebraMap Seeds (FractionRing Seeds)
  have fi:Function.Injective f:=IsFractionRing.injective _ _
  have hc:IsCoprime (A.map f) (B.map f):=by
    apply IsRelPrime.isCoprime
    intro d da db
    have dn:d ≠ 0:=by
      intro dz
      exact (Polynomial.map_ne_zero_iff fi).mpr ha (zero_dvd_iff.mp (dz ▸ da))
    let Q:=IsLocalization.integerNormalization (nonZeroDivisors Seeds) d
    obtain ⟨t,ht,scale⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) d
    have eq:C (f Q.content) * Q.primPart.map f = C (f t) * d:=by
      rw [← Polynomial.map_C,← Polynomial.map_mul,← Q.eq_C_content_mul_primPart]
      simpa only [Algebra.smul_def,Polynomial.algebraMap_apply] using scale
    have tn:f t ≠ 0:= (map_ne_zero_iff _ fi).mpr (nonZeroDivisors.ne_zero ht)
    have div:Q.primPart.map f ∣ d:=by
      apply (isUnit_C.mpr tn.isUnit).dvd_mul_left.mp
      rw [← eq]
      exact dvd_mul_left _ _
    have un:IsUnit Q.primPart:=cop
      (Q.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans da))
      (Q.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans db))
    have cn:f Q.content ≠ 0:=by
      intro hz
      exact mul_ne_zero (C_ne_zero.mpr tn) dn (by rw [← eq,hz,map_zero,zero_mul])
    have unit:IsUnit (C (f t) * d):=by
      rw [← eq]
      exact (isUnit_C.mpr cn.isUnit).mul (un.map (mapRingHom f))
    exact isUnit_of_dvd_unit (dvd_mul_left d _) unit
  intro zero
  apply Polynomial.resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective fi,natDegree_map_eq_of_injective fi,
    Polynomial.resultant_map_map,zero,map_zero]

private theorem prime_pair {G:Jet} (prime:Prime G) (slope:G.natDegree = 1) :
    G.coeff 1 ≠ 0 ∧ IsRelPrime (G.coeff 1) (-G.coeff 0):=by
  constructor
  · rw [← slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr prime.ne_zero
  intro d hd hd'
  have h0:d ∣ G.coeff 0:=by
    obtain ⟨q,hq⟩:=hd'
    exact ⟨-q,by linear_combination -hq⟩
  have prim:=prime.irreducible.isPrimitive (slope.trans_ne one_ne_zero)
  apply prim d
  rw [eq_X_add_C_of_natDegree_le_one slope.le]
  exact dvd_add ((_root_.map_dvd C hd).mul_right _) (_root_.map_dvd C h0)

private theorem graph_law {G:Jet} (slope:G.natDegree = 1) {t:K} {S:Polynomial K}
    (hit:jetAt G t S = 0) :
    markEval t S (G.coeff 1) * atX S.derivative = markEval t S (-G.coeff 0):=by
  let ev:=eval₂RingHom (markEval t S) (atX S.derivative)
  change ev G = 0 at hit
  have h:=congrArg ev (eq_X_add_C_of_natDegree_le_one slope.le)
  simp only [ev,map_add,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X] at h
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left (h.symm.trans hit)

def singularFee (r s:ℕ):= (2*r+1)*((p+1)*s)

/-- No division by a specialized denominator. For a denominator constant
in Y its constant coefficient alone suffices. -/
theorem singular_count {r s:ℕ} (hr:r ≤ 6) (hs:s ≤ 55)
    {A B:Equation} (a:Box r s A) (b:Box (r+1) s B)
    (ha:A ≠ 0) (cop:IsRelPrime A B)
    (T:Finset K) (label:K → K) (inj:Function.Injective label) (S:K → Polynomial K)
    (zero: ∀ x ∈ T,markEval (label x) (S x) A = 0)
    (zero' : ∀ x ∈ T,markEval (label x) (S x) B = 0) :
    T.card ≤ singularFee r s:=by
  let z (x:K):=seedEmbedding (label x)
  let pts:=T.image z
  have card:pts.card = T.card:=card_image_of_injective T (seedEmbedding.injective.comp inj)
  rw [← card]
  by_cases constant:A.natDegree = 0
  · have ac:A = C (A.coeff 0):=eq_C_of_natDegree_eq_zero constant
    have nz:A.coeff 0 ≠ 0:=fun h => ha (ac.trans (by rw [h,map_zero]))
    have bound:=K1_10.frobenius_coefficient_exception_count p s s (by decide) (A.coeff 0) nz
      (((A.coeff 0).degreeOf_le_totalDegree 0).trans (a.2 0))
      (hs.trans_lt (by decide:55 < p))
      (((A.coeff 0).degreeOf_le_totalDegree 1).trans (a.2 0)) pts (by
        intro v hv
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
        have h:=zero x hx
        rw [ac] at h
        change (C (A.coeff 0)).eval₂ (graphEval (label x)) (atX (S x)) = 0 at h
        rw [eval₂_C] at h
        exact h)
    apply bound.trans
    rw [singularFee,add_mul p,one_mul,Nat.add_comm s]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have cost:B.natDegree*s + A.natDegree*s ≤ (2*r+1)*s:=by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right s ((Nat.add_le_add b.1 a.1).trans_eq (by omega))
  have small: (2*r+1)*s < p:=
    (Nat.mul_le_mul (show 2*r+1 ≤ 13 by omega) hs).trans_lt (by decide)
  have count:=Lower6960.ThirdPole.count_common p (by decide) A B s s s s
    (fun n => ⟨((A.coeff n).degreeOf_le_totalDegree 0).trans (a.2 n),
      ((A.coeff n).degreeOf_le_totalDegree 1).trans (a.2 n)⟩)
    (fun n => ⟨((B.coeff n).degreeOf_le_totalDegree 0).trans (b.2 n),
      ((B.coeff n).degreeOf_le_totalDegree 1).trans (b.2 n)⟩)
    (Or.inl constant) (proper ha cop) (cost.trans_lt small) pts (by
      intro v hv
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
      exact ⟨atX (S x),by rw [eval_map]; exact zero x hx,by rw [eval_map]; exact zero' x hx⟩)
  exact count.trans ((Nat.add_le_add cost (Nat.mul_le_mul_left p cost)).trans_eq
    (by unfold singularFee; ring))


section Graph
variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
  {Γ T:Finset K} (F:P1.FamilyAt 179506 M Γ)

/-- Native graph version, usable directly with the differential law on
owners. The same label and scalar are used at good and bad marks. -/
theorem graph_count (sub:T ⊆ Γ) (height:M.overhead ≤ 3062)
    {r s:ℕ} (rp:1 ≤ r) (hr:r ≤ 6) (hs:s ≤ 55)
    {A B:Equation} (a:Box r s A) (b:Box (r+1) s B)
    (ha:A ≠ 0) (cop:IsRelPrime A B) (hj:jacNum A B = 0)
    (law: ∀ x ∈ T,evAt F x A * atX (F.scalar x).derivative = evAt F x B) :
    T.card ≤ singularFee r s + regularFee r s:=by
  let bad:=T.filter (fun x => evAt F x A = 0)
  have inj:Function.Injective M.label:=fun x y h => sub_left_injective (b:=M.shift) h
  have sing:=singular_count hr hs a b ha cop bad M.label inj F.scalar
    (fun x hx => (mem_filter.mp hx).2) (by
      intro x hx
      have h:=law x (mem_filter.mp hx).1
      have z:evAt F x A = 0:= (mem_filter.mp hx).2
      rw [z,zero_mul] at h
      exact h.symm)
  have remain:T \ bad ⊆ T:=sdiff_subset
  have good:=regular_count F (remain.trans sub) height rp hr hs a b ha hj
    (fun x hx => law x (remain hx))
    (fun x hx zero => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨remain hx,zero⟩))
  have split: (T \ bad).card + bad.card = T.card:=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← split,add_comm]
  exact Nat.add_le_add sing good

/-- Coefficient form of the two public bounds jetDegree_le and seedDegree_le. -/
theorem incident_count (sub:T ⊆ Γ) (height:M.overhead ≤ 3062)
    {G:Jet} {a s:ℕ} (ha:2 ≤ a) (hi:a ≤ 7) (hs:s ≤ 55)
    (prime:Prime G) (slope:G.natDegree = 1)
    (jet: ∀ j i,(G.coeff j).coeff i ≠ 0 → i+j ≤ a)
    (seed: ∀ j i,((G.coeff j).coeff i).totalDegree ≤ s)
    (zero:jacNum (G.coeff 1) (-G.coeff 0) = 0)
    (on: ∀ x ∈ T,jetAt G (M.label x) (F.scalar x) = 0) :
    T.card ≤ singularFee (a-1) s + regularFee (a-1) s:=by
  have dy: (G.coeff 1).natDegree ≤ a-1:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi'
    by_contra h
    have:=jet 1 i h
    omega
  have ny: (G.coeff 0).natDegree ≤ a-1+1:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi'
    by_contra h
    have:=jet 0 i h
    omega
  have den:Box (a-1) s (G.coeff 1):= ⟨dy,seed 1⟩
  have num:Box (a-1+1) s (-G.coeff 0):=by
    refine ⟨by simpa using ny,fun i => ?_⟩
    simpa [coeff_neg] using seed 0 i
  obtain ⟨ne,cop⟩:=prime_pair prime slope
  exact graph_count F sub height (by omega) (by omega) hs den num ne cop zero
    (fun x hx => graph_law slope (on x hx))

end Graph

def orderTwoCoeff (r s:ℕ):ℕ:=
  (82+34*r)*s^2 + 2*(1110+34*s)*r*s

private theorem fits {r s:ℕ} (rp:1 ≤ r) (sp:2 ≤ s) :
    regularFee r s * 179506^2 ≤ orderTwoCoeff r s * (2*262144*134133)^2:=by
  have bound:regularFee r s ≤ 359831932689801 * (r*s):=by
    unfold regularFee
    calc
      _ ≤ ((50*(268265+1)+1)*r) * ((2*(50*268265)+1)*s):=
        Nat.mul_le_mul (by omega) (by omega)
      _ = _:=by ring
  have low:2356 * (r*s) ≤ orderTwoCoeff r s:=by
    unfold orderTwoCoeff
    apply le_trans _ (Nat.le_add_left _ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_right r (by omega))
  calc
    _ ≤ (359831932689801 * (r*s)) * 179506^2:=Nat.mul_le_mul_right _ bound
    _ = (359831932689801 * 179506^2) * (r*s):=by ring
    _ ≤ (2356 * (2*262144*134133)^2) * (r*s):=Nat.mul_le_mul_right _ (by decide)
    _ = 2356 * (r*s) * (2*262144*134133)^2:=by ring
    _ ≤ _:=Nat.mul_le_mul_right _ low

/-- Price (J) for every actual incident subset, in the zero case.
Only the upper endpoint of the signed overhead interval is needed. -/
theorem zero_jacobian {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
    {Γ T:Finset K} (F:P1.FamilyAt 179506 M Γ)
    (sub:T ⊆ Γ) (height:M.overhead ≤ 3062)
    {G:Jet} {a s:ℕ} (ha:2 ≤ a) (hi:a ≤ 7) (sp:2 ≤ s) (hs:s ≤ 55)
    (prime:Prime G) (slope:G.natDegree = 1)
    (jet: ∀ j i,(G.coeff j).coeff i ≠ 0 → i+j ≤ a)
    (seed: ∀ j i,((G.coeff j).coeff i).totalDegree ≤ s)
    (zero:jacNum (G.coeff 1) (-G.coeff 0) = 0)
    (on: ∀ x ∈ T,jetAt G (M.label x) (F.scalar x) = 0) :
    (T.card:ℚ) ≤ (((2*a-1)*((p+1)*s):ℕ):ℚ) +
      (orderTwoCoeff (a-1) s:ℚ) * (2*(Fintype.card I:ℚ)*134133/179506)^2:=by
  have total:=incident_count F sub height ha hi hs prime slope jet seed zero on
  unfold singularFee at total
  rw [show 2*(a-1)+1 = 2*a-1 by omega] at total
  have h: (T.card:ℚ) ≤ ((((2*a-1)*((p+1)*s)) + regularFee (a-1) s:ℕ):ℚ):=
    by exact_mod_cast total
  rw [Nat.cast_add] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2^18),
    div_pow,← mul_div_assoc,le_div_iff₀ (by norm_num)]
  exact_mod_cast fits (r:=a-1) (by omega) sp


/-- Convert the public P₂ expression to the ordinary derivative
numerator. Here C₀ is the constant coefficient in the slope variable. -/
theorem advance_neg (A C₀:Equation) :
    advance A (-C₀) 1 (-C₀) =
      A * C₀ * (C₀.derivative + Differential.mapCoeffs A) -
        A^2 * Differential.mapCoeffs C₀ - C₀^2 * A.derivative:=by
  simp only [advance,flow,map_neg,Nat.cast_one]
  ring

/-- Compatibility with any rational presentation. Take e to be the
fraction map, dSeed to be the two lifted seed partials, V the slope and W
the second Hasse jet. The hypotheses are just the product rule, the
action on coefficients and the two cleared substitution identities. -/
theorem jacNum_of_rational {E:Type*} [Field E] (e:Equation →+* E)
    (inj:Function.Injective e) (dSeed:Fin 2 → E → E)
    (prod: ∀ i x y,dSeed i (x*y) = x * dSeed i y + y * dSeed i x)
    (lift: ∀ i P,dSeed i (e P) = e (seedD i P))
    {A B:Equation} {V W:E}
    (first:e A * V = e B) (second:e A ^ 3 * (2*W) = e (advance A B 1 B))
    (det:dSeed 0 V * dSeed 1 W - dSeed 1 V * dSeed 0 W = 0):jacNum A B = 0:=by
  have two (i):dSeed i 2 = 0:=by
    have h:=lift i ((2:ℕ):Equation)
    rw [(seedD i).map_natCast,map_zero,map_natCast] at h
    simpa only [Nat.cast_ofNat] using h
  have cube (i) (x:E):dSeed i (x^3) = 3*x^2*dSeed i x:=by
    rw [show x^3 = x*x*x by ring,prod,prod]
    ring
  have v (i):e (part A i 1 B) = e A ^ 2 * dSeed i V:=by
    have h:=congrArg (dSeed i) first
    rw [prod,lift,lift] at h
    simp only [part,map_sub,map_mul,Nat.cast_one,map_one]
    linear_combination -(e A) * h + e (seedD i A) * first
  have w (i):e (part A i 3 (advance A B 1 B)) = 2 * e A ^ 4 * dSeed i W:=by
    have h:=congrArg (dSeed i) second
    rw [prod,prod,cube,two,lift,lift] at h
    simp only [part,Nat.cast_ofNat,map_sub,map_mul,map_ofNat]
    linear_combination -(e A) * h + 3 * e (seedD i A) * second
  apply inj
  simp only [jacNum,map_sub,map_mul,map_zero,v,w]
  linear_combination 2 * e A ^ 6 * det


end
end Koala6980.Part36
