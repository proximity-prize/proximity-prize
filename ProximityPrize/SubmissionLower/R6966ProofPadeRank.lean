import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6966ProofTerminalProjection
import ProximityPrize.SubmissionLower.R6966ProofPadeCoverage

/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, Bolton Bailey
-/
-- Adapted from Mathlib/Algebra/MvPolynomial/NoZeroDivisors.lean.
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]
theorem totalDegree_mul_of_isDomain {f g : MvPolynomial σ R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    totalDegree (f * g) = totalDegree f + totalDegree g := by
  cases exists_wellFoundedGT σ
  simp [← degree_degLexDegree, MonomialOrder.degree_mul hf hg]

end MvPolynomial

section ZMerged_R6966ProofPadeJetOrder
set_option Elab.async false

namespace Research6966.PadeJetOrder
open Polynomial Finset Ideal
open scoped Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

/-- Powers of the ideal (p,V) have explicit divisibility conditions on
every slope coefficient, including those above the requested precision. -/
theorem origin_order (p:R) (Q:R[X]) (k:ℕ) :
    Q ∈ (Ideal.span ({C p,Polynomial.X}:Set R[X]))^k ↔ ∀ j,p^(k-j)∣Q.coeff j := by
  classical
  let I : Ideal R[X] := Ideal.span {C p}
  let J : Ideal R[X] := Ideal.span {Polynomial.X}
  have span : Ideal.span ({C p,Polynomial.X}:Set R[X])=I⊔J := by
    rw [←Ideal.span_union,Set.singleton_union]
  constructor
  · intro contact j
    by_cases small:k≤j
    · simp [Nat.sub_eq_zero_of_le small]
    have pair (n:ℕ) : (I⊔J)^(n+j)≤I^n ⊔ J^(j+1) := by
      rw [←Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
      apply Finset.sup_le
      intro i hi
      by_cases hn : n ≤ i
      · exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right hn).trans le_sup_left))
      · exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans
          ((Ideal.pow_le_pow_right (by omega : j+1≤n+j-i)).trans le_sup_right))
    have q:=pair (k-j)
    rw [Nat.sub_add_cancel (by omega : j≤k)] at q
    rw [span] at contact
    obtain ⟨a,ha,b,hb,ab⟩:= Submodule.mem_sup.mp (q contact)
    obtain ⟨u,hu⟩ : C (p^(k-j))∣a := Ideal.mem_span_singleton.mp (by simpa [I,Ideal.span_singleton_pow] using ha)
    obtain ⟨v,hv⟩ : Polynomial.X^(j+1)∣b := Ideal.mem_span_singleton.mp (by simpa [J,Ideal.span_singleton_pow] using hb)
    rw [←ab,hu,hv,coeff_add,coeff_C_mul,coeff_X_pow_mul']
    simp
  · intro coeff
    let H:=Ideal.span ({C p,Polynomial.X}:Set R[X])
    have pin:C p∈H := Ideal.subset_span (by simp)
    have xin:(Polynomial.X:R[X])∈H := Ideal.subset_span (by simp)
    rw [Q.as_sum_support_C_mul_X_pow]
    apply Ideal.sum_mem
    intro j hj
    obtain ⟨u,hu⟩ := coeff j
    have part:=Ideal.mul_mem_mul (Ideal.pow_mem_pow pin (k-j)) (Ideal.pow_mem_pow xin j)
    rw [←pow_add] at part
    have paid : C p^(k-j)*Polynomial.X^j∈H^k := Ideal.pow_le_pow_right (by omega) part
    rw [hu,map_mul,C_pow]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using (H^k).mul_mem_left (C u) paid

variable {K : Type*} [Field K]

private theorem translate_ideal (y v:K) :
    (TerminalProjection.fibrePoint y v).map (taylorEquiv (C v)).toRingEquiv =
      Ideal.span ({C (Polynomial.X-C y),Polynomial.X}:Set K[X][X]) := by
  rw [TerminalProjection.fibrePoint,Ideal.map_span]
  congr 1
  have hc (p:K[X]) : (taylorEquiv (C v)) (C p)=C p := taylor_C _ _
  have hx : (taylorEquiv (C v)) Polynomial.X = Polynomial.X+C (C v) := taylor_X _
  simp [Set.image_insert_eq,Set.image_singleton,hc,hx]

theorem point_order_iff (Q:K[X][X]) (y v:K) (k:ℕ) :
    Q∈(TerminalProjection.fibrePoint y v)^k ↔
      ∀ j,(Polynomial.X-C y)^(k-j)∣(taylor (C v) Q).coeff j := by
  rw [←origin_order]
  have eq := Ideal.map_pow (taylorEquiv (C v)).toRingEquiv (TerminalProjection.fibrePoint y v) k
  rw [translate_ideal] at eq
  rw [←eq]
  exact Ideal.apply_mem_of_equiv_iff.symm

/-- At a regular point of a primitive slope-linear graph, dividing by
the graph removes at most one order of contact. -/
theorem strip (A B : K[X]) (R:K[X][X]) (y v:K) (k:ℕ) (reg:A.eval y≠0)
    (onG:A.eval y*v=B.eval y)
    (order:(C A*Polynomial.X-C B)*R∈(TerminalProjection.fibrePoint y v)^(k+1)) :
    R∈(TerminalProjection.fibrePoint y v)^k := by
  classical
  let p : K[X]:=Polynomial.X-C y
  let D := A*C v-B
  have divD:p∣D := by apply dvd_iff_isRoot.mpr;simp [D,IsRoot,onG]
  have co:IsCoprime A p := by
    obtain ⟨q,hq⟩ : p∣A-C (A.eval y) := by apply dvd_iff_isRoot.mpr;simp [IsRoot]
    refine ⟨C (A.eval y)⁻¹,-C (A.eval y)⁻¹*q,?_⟩
    have inv:C (A.eval y)⁻¹*C (A.eval y)=(1:K[X]) := by rw [←C_mul,inv_mul_cancel₀ reg,C_1]
    linear_combination C (A.eval y)⁻¹*hq+inv
  let S:=taylor (C v) R
  have shifted : taylor (C v) ((C A*Polynomial.X-C B)*R) = C A*(Polynomial.X*S)+C D*S := by
    simp only [taylor_mul,map_sub,taylor_C,taylor_X,S,D,map_mul]
    ring
  have known := (point_order_iff _ y v (k+1)).mp order
  apply (point_order_iff _ y v k).mpr
  have all (l j:ℕ) (jl:k-j=l) : p^l∣S.coeff j := by
    induction l generalizing j with
    | zero => simp
    | succ l ih =>
      have next := ih (j+1) (by omega)
      have higher := known (j+1)
      rw [shifted,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,
        show k+1-(j+1)=l+1 by omega] at higher
      have d : p^(l+1)∣D*S.coeff (j+1) := by
        rw [pow_succ']
        exact mul_dvd_mul divD next
      exact (co.symm.pow_left).dvd_of_dvd_mul_left ((dvd_add_left d).mp higher)
  exact fun j=>all (k-j) j rfl

#print axioms origin_order
#print axioms strip

/-- At a point off the graph its constant Taylor coefficient is a unit
modulo the ordinate factor. Division preserves the entire order. -/
theorem strip_off (A B:K[X]) (R:K[X][X]) (y v:K) (k:ℕ) (miss:A.eval y*v≠B.eval y)
    (order:(C A*Polynomial.X-C B)*R∈(TerminalProjection.fibrePoint y v)^k) :
    R∈(TerminalProjection.fibrePoint y v)^k := by
  classical
  let p:K[X]:=Polynomial.X-C y
  let D:=A*C v-B
  have nz:D.eval y≠0:=by simpa only [D,eval_sub,eval_mul,eval_C,sub_ne_zero] using miss
  have co:IsCoprime D p := by
    obtain ⟨q,hq⟩ : p∣D-C (D.eval y) := by apply dvd_iff_isRoot.mpr;simp [IsRoot]
    refine ⟨C (D.eval y)⁻¹,-C (D.eval y)⁻¹*q,?_⟩
    have inv:C (D.eval y)⁻¹*C (D.eval y)=(1:K[X]) := by rw [←C_mul,inv_mul_cancel₀ nz,C_1]
    linear_combination C (D.eval y)⁻¹*hq+inv
  let S:=taylor (C v) R
  have shifted : taylor (C v) ((C A*Polynomial.X-C B)*R)=C A*(Polynomial.X*S)+C D*S := by
    simp only [taylor_mul,map_sub,taylor_C,taylor_X,S,D,map_mul]
    ring
  have known:=(point_order_iff _ y v k).mp order
  apply (point_order_iff _ y v k).mpr
  intro j
  change p^(k-j)∣S.coeff j
  induction j with
  | zero =>
    have left:=known 0
    rw [shifted,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,mul_zero,zero_add] at left
    exact co.symm.pow_left.dvd_of_dvd_mul_left left
  | succ j ih =>
    have prev:p^(k-(j+1))∣A*S.coeff j :=
      dvd_mul_of_dvd_right ((pow_dvd_pow p (show k-(j+1)≤k-j by omega)).trans ih) _
    have left:=known (j+1)
    rw [shifted,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul] at left
    exact co.symm.pow_left.dvd_of_dvd_mul_left ((dvd_add_right prev).mp left)

#print axioms strip_off
end
end Research6966.PadeJetOrder

end ZMerged_R6966ProofPadeJetOrder

section ZMerged_R6966ProofPadePowers
set_option Elab.async false

namespace Research6966.Pade
open Polynomial Finset
open scoped Polynomial
noncomputable section
variable {K:Type*} [Field K]

def jetVars : K[X][X] ≃ₐ[K] MvPolynomial (Fin 2) K :=
  (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm).trans
    (MvPolynomial.finSuccEquiv K 1).symm

private theorem coeff_vars (P:K[X][X]) (d:Fin 2 →₀ ℕ) :
    (jetVars P).coeff d=(P.coeff (d 0)).coeff (d 1) := by
  let Q:=P.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingHom
  change ((MvPolynomial.finSuccEquiv K 1).symm Q).coeff d=_
  rw [←Finsupp.cons_tail d,←MvPolynomial.finSuccEquiv_coeff_coeff,AlgEquiv.apply_symm_apply]
  simp only [Q,Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm (P.coeff (d 0))).coeff d.tail=_
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm];rfl

def totalJet (P:K[X][X]) := (jetVars P).totalDegree

theorem totalJet_mul {P Q:K[X][X]} (p:P≠0) (q:Q≠0) : totalJet (P*Q)=totalJet P+totalJet Q := by
  unfold totalJet
  rw [map_mul,MvPolynomial.totalDegree_mul_of_isDomain ((map_ne_zero_iff _ jetVars.injective).mpr p)
    ((map_ne_zero_iff _ jetVars.injective).mpr q)]

theorem totalJet_le (P:K[X][X]) (b:ℕ) :
    totalJet P≤b ↔ ∀ j i,(P.coeff j).coeff i≠0 → i+j≤b := by
  classical
  have add (d:Fin 2→₀ℕ) : d.sum (fun _ n=>n)=d 1+d 0 := by
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two,Nat.add_comm]
  constructor
  · intro bound j i nz
    let d:Fin 2→₀ℕ := Finsupp.equivFunOnFinite.symm ![j,i]
    have mem : d∈(jetVars P).support := MvPolynomial.mem_support_iff.mpr (by rw [coeff_vars];exact nz)
    have h: d.sum (fun _ n=>n)≤b := (MvPolynomial.le_totalDegree mem).trans bound
    rw [add] at h;exact h
  · intro bound
    apply Finset.sup_le
    intro d hd
    apply (add d).le.trans
    exact bound _ _ (coeff_vars P d ▸ MvPolynomial.mem_support_iff.mp hd)

def Row.polynomial (G:Row K) : K[X][X] := C G.a*Polynomial.X-C G.b

theorem Row.slope_degree {G:Row K} (p:G.primitive) : G.polynomial.natDegree=1 := by
  unfold Row.polynomial
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_sub_le ..).trans;apply max_le
    · rw [natDegree_mul (C_ne_zero.mpr p.1) X_ne_zero,natDegree_C,natDegree_X]
    · simp
  · simpa [coeff_sub,coeff_C_mul] using p.1

theorem Row.polynomial_ne {G:Row K} (p:G.primitive) : G.polynomial ≠ 0 := by
  intro z
  have h:=G.slope_degree p
  simp [z] at h

theorem Row.polynomial_primitive {G:Row K} (p:G.primitive) : G.polynomial.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro d hd
  have div := (C_dvd_iff_dvd_coeff d _).mp hd
  have da : d∣G.a := by simpa [Row.polynomial,coeff_sub,coeff_C_mul] using div 1
  have db : d∣G.b := by simpa [Row.polynomial,coeff_sub,coeff_C_mul] using div 0
  obtain ⟨u,v,eq⟩:=p.2
  apply isUnit_iff_dvd_one.mpr
  rw [←eq]
  exact dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)

theorem Row.total_polynomial {G:Row K} (p:G.primitive) : totalJet G.polynomial=G.graphDegree := by
  apply le_antisymm
  · apply (totalJet_le ..).mpr
    intro j i nz
    rcases j with _|j
    · have non : G.b.coeff i≠0 := by simpa [Row.polynomial,coeff_sub,coeff_C_mul] using nz
      exact (le_natDegree_of_ne_zero non).trans (le_max_right ..)
    rcases j with _|j
    · have non : G.a.coeff i≠0 := by simpa [Row.polynomial,coeff_sub,coeff_C_mul] using nz
      exact (Nat.add_le_add_right (le_natDegree_of_ne_zero non) 1).trans (le_max_left ..)
    · have := coeff_eq_zero_of_natDegree_lt (show G.polynomial.natDegree<j+2 by rw [G.slope_degree p];omega)
      simp [this] at nz
  · apply max_le
    · have h := (totalJet_le G.polynomial _).mp le_rfl 1 G.a.natDegree
      apply h
      simp [Row.polynomial,leadingCoeff_ne_zero.mpr p.1]
    · by_cases zero:G.b=0
      · simp [zero]
      have h := (totalJet_le G.polynomial _).mp le_rfl 0 G.b.natDegree
      apply (by simpa using h : ((G.polynomial.coeff 0).coeff G.b.natDegree≠0) → G.b.natDegree≤_)
      simp [Row.polynomial,leadingCoeff_ne_zero.mpr zero]

private theorem roots_degree (ys:Finset K) : (∏ y∈ys,(Polynomial.X-C y : K[X])).natDegree=ys.card := by
  rw [natDegree_prod ys (fun y=>Polynomial.X-C y) (fun y _=>X_sub_C_ne_zero y)]
  simp

/-- A nonmultiplicative row has enough room for every vanishing order on
the graph in a single univariate restriction. -/
theorem bezout_sheet_order {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀ y∈ys,G.err v y=0) (Q:K[X][X]) (b j k:ℕ) (bt:totalJet Q≤b) (sj:Q.natDegree≤j)
    (order:∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k)
    (avoids:¬G.polynomial∣Q) : ys.card*k≤b+(G.graphDegree-1)*min b j := by
  have non : Q≠0 := fun z=>avoids (z ▸ dvd_zero _)
  have degree:Q.natDegree≤b := by
    have q:Q.coeff Q.natDegree≠0:=by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr non
    have h := (totalJet_le Q b).mp bt Q.natDegree (Q.coeff Q.natDegree).natDegree
      (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr q)
    omega
  have cap := le_min degree sj
  have regular (y) (hy:y∈ys) : G.a.eval y≠0 := by
    intro zero
    have bzero:G.b.eval y=0 := by simpa [Row.err,zero] using graph y hy
    obtain ⟨u,w,bz⟩:=gp.2
    have H:=congrArg (eval y) bz
    simp [zero,bzero] at H
  have dv := TerminalProjection.all_sheets G.a G.b Q ys v (min b j) k cap (fun y hy=>
    ⟨regular y hy,sub_eq_zero.mp (graph y hy),order y hy⟩)
  have nz:=TerminalProjection.nonzero_of_avoids G.a G.b Q _ cap gp.1 (G.polynomial_primitive gp) avoids
  have lower:=natDegree_le_of_dvd dv nz
  rw [natDegree_pow,roots_degree,Nat.mul_comm] at lower
  apply lower.trans
  refine TerminalProjection.ordinate_width G.a G.b Q _ G.graphDegree b cap
    (by unfold Row.graphDegree;omega) (by unfold Row.graphDegree;omega) (le_max_right ..) ?_
  intro i hi
  have le:Q.coeff i≠0:=mem_support_iff.mp hi
  exact (totalJet_le Q b).mp bt i _ (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr le)

/-- Successive forcing for exactly the row, degree and order budget
used by the physical terminal cut. -/
theorem forced_power {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀y∈ys,G.err v y=0) (Q:K[X][X]) (b j k t:ℕ) (bt:totalJet Q≤b) (sj:Q.natDegree≤j)
    (ord:∀y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) (tk:t≤k)
    (forces:∀ i<t,i*G.graphDegree≤b → i≤j →
        b-i*G.graphDegree+(G.graphDegree-1)*min (b-i*G.graphDegree) (j-i)
        < ys.card*(k-i)) : G.polynomial^t ∣ Q := by
  classical
  by_cases z:Q=0
  · simp [z]
  have gn:=G.polynomial_ne gp
  have powers (i:ℕ) : i≤t → ∃ R:K[X][X],Q=G.polynomial^i*R ∧
      ∀y∈ys,R∈(TerminalProjection.fibrePoint y (v y))^(k-i) := by
    induction i with
    | zero => intro _;exact ⟨Q,by simp,by simpa using ord⟩
    | succ i ih =>
      intro next
      obtain ⟨R,eq,contact⟩:=ih (by omega)
      have rn:R≠0:= right_ne_zero_of_mul (eq ▸ z)
      have powdeg (n:ℕ) : totalJet (G.polynomial^n)=n*G.graphDegree := by
        induction n with
        | zero => simp [totalJet,jetVars]
        | succ n h =>
          rw [pow_succ,totalJet_mul (pow_ne_zero _ gn) gn,h,G.total_polynomial gp,Nat.succ_mul]
      have total:=bt
      have slope:=sj
      rw [eq,totalJet_mul (pow_ne_zero _ gn) rn,powdeg] at total
      rw [eq,natDegree_mul (pow_ne_zero _ gn) rn,natDegree_pow,G.slope_degree gp,mul_one] at slope
      have bd:totalJet R≤b-i*G.graphDegree := by omega
      have jd:R.natDegree≤j-i := by omega
      have div : G.polynomial∣ R := by
        by_contra no
        exact (Nat.not_le_of_lt (forces i (by omega) (by omega) (by omega)))
          (bezout_sheet_order gp ys v graph R _ _ _ bd jd contact no)
      obtain ⟨T,hT⟩:=div
      refine ⟨T,by rw [eq,hT,pow_succ,mul_assoc],?_⟩
      intro y hy
      have hit:=sub_eq_zero.mp (graph y hy)
      have reg : G.a.eval y≠0 := by
        intro hz
        change G.a.eval y*v y=G.b.eval y at hit
        obtain ⟨l,w,one⟩:=gp.2
        have test:=congrArg (eval y) one
        simp [←hit,hz] at test
      apply PadeJetOrder.strip G.a G.b T y (v y) (k-(i+1)) reg hit
      rw [show k-(i+1)+1=k-i by omega]
      exact hT ▸ contact y hy
  obtain ⟨R,eq,_⟩:=powers t le_rfl
  exact ⟨R,eq⟩

#print axioms bezout_sheet_order
#print axioms forced_power

/-- Number charged by the physical quotient receipt, using a rounded-up
division only when a positive number of graph factors is forced. -/
def layers (a n b j k:ℕ) : ℕ :=
  let width:=b+(a-1)*min b j
  if width<n*k then min k (1+(n*k-width-1)/(n-(2*a-1))) else 0

theorem layers_force {a n b j k i:ℕ} (ap:0<a) (many:2*a-1<n)
    (active:i<layers a n b j k) (ib:i*a≤b) (ij:i≤j) :
    b-i*a+(a-1)*min (b-i*a) (j-i)<n*(k-i) := by
  let width:=b+(a-1)*min b j
  by_cases excess:width<n*k
  · change i<(if width<n*k then min k (1+(n*k-width-1)/(n-(2*a-1))) else 0) at active
    rw [ite_eq_left excess,lt_min_iff] at active
    have ik:=active.1.le
    have div:i≤(n*k-width-1)/(n-(2*a-1)):=by omega
    have spend: i*(n-(2*a-1))≤n*k-width-1 :=
      (Nat.le_div_iff_mul_le (by omega)).mp div
    have split:i*(n-(2*a-1))+i*(2*a-1)=i*n:=by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have full:n*(k-i)+i*n=n*k:=by
      rw [Nat.mul_comm i n,←Nat.mul_add,Nat.sub_add_cancel ik]
    have ia : i ≤ i*a := by simpa only [mul_one] using Nat.mul_le_mul_left i (show 1≤a from ap)
    have drop:min (b-i*a) (j-i)+i≤min b j := by
      have l:=min_le_left (b-i*a) (j-i)
      have r:=min_le_right (b-i*a) (j-i)
      omega
    have cols:=Nat.mul_le_mul_left (a-1) drop
    rw [Nat.mul_add] at cols
    have reduced:b-i*a+(a-1)*min (b-i*a) (j-i)+i*(2*a-1)≤width := by
      dsimp only [width]
      rw [show 2*a-1=a+(a-1) by omega,Nat.mul_add,Nat.mul_comm i (a-1)]
      omega
    omega
  · simp [layers,show ¬b+(a-1)*min b j<n*k from excess] at active

theorem forced_layers {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀y∈ys,G.err v y=0) (Q:K[X][X]) (b j k:ℕ) (bt:totalJet Q≤b) (sj:Q.natDegree≤j)
    (ord:∀y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k)
    (many:2*G.graphDegree-1<ys.card) :
    G.polynomial^(layers G.graphDegree ys.card b j k) ∣ Q := by
  apply forced_power gp ys v graph Q b j k _ bt sj ord
  · dsimp only [layers]
    split
    · exact min_le_left ..
    · exact Nat.zero_le _
  · intro i hi ib ij
    exact layers_force (by unfold Row.graphDegree;omega) many hi ib ij

#print axioms forced_layers
end
end Research6966.Pade

end ZMerged_R6966ProofPadePowers

section ZMerged_R6966ProofPadeRank
set_option Elab.async false

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 12
namespace Research6966.PadeRank
open Polynomial Finset Module
open Pade (Row totalJet totalJet_le totalJet_mul)
open scoped Polynomial
noncomputable section

/-- Bounds are exclusive, so empty quotient boxes have dimension zero. -/
def positions (b j : ℕ) : Finset (ℕ×ℕ) :=
  ((range j) ×ˢ (range b)).filter (fun t=>t.1+t.2<b)

private theorem position {b j l i:ℕ} :
    (l,i)∈positions b j ↔ l<j ∧ i+l<b := by
  simp [positions,Nat.add_comm];omega

variable {K : Type*} [Field K]
abbrev Plane (K:Type*) [Semiring K] := K[X][X]

def box (K:Type*) [Field K] (b j:ℕ) : Submodule K (Plane K) where
  carrier := {P | ∀ l i, (l,i)∉positions b j → (P.coeff l).coeff i=0}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hp hq l i out
    simp only [coeff_add,hp l i out,hq l i out,add_zero]
  smul_mem' := by
    intro c P hp l i out
    simp [hp l i out]

private def readBox (b j:ℕ) : box K b j →ₗ[K] (positions b j→K) where
  toFun P x:=((P.val.coeff x.val.1).coeff x.val.2)
  map_add' := by intro x y;funext i;simp
  map_smul' := by intro r x;funext i;simp

private theorem read_injective (b j:ℕ) : Function.Injective (readBox (K:=K) b j) := by
  intro P Q eq
  apply Subtype.ext
  ext l i
  by_cases yes:(l,i)∈positions b j
  · exact congrFun eq ⟨(l,i),yes⟩
  · rw [P.property l i yes,Q.property l i yes]

private def pack (b j:ℕ) (f:positions b j→K) : Plane K :=
  ∑ s:positions b j,monomial s.val.1 (monomial s.val.2 (f s))

private theorem pack_coeff (b j:ℕ) (f:positions b j→K) (l i:ℕ) :
    ((pack b j f).coeff l).coeff i = if h:(l,i)∈positions b j then f ⟨(l,i),h⟩ else 0 := by
  classical
  simp only [pack,finsetSum_coeff]
  have zero (s:positions b j) (ne:s.val≠(l,i)) :
      (((monomial s.val.1 (monomial s.val.2 (f s)) : Plane K).coeff l).coeff i)=0 := by
    by_cases h:s.val.1=l
    · have q:s.val.2≠i:=fun e=>ne (Prod.ext h e)
      simp [coeff_monomial,h,q]
    · simp [coeff_monomial,h]
  split
  · rename_i yes
    let s:positions b j:=⟨(l,i),yes⟩
    rw [Finset.sum_eq_single s]
    · simp [s,coeff_monomial]
    · intro t _ ne;exact zero t (fun h=>ne (Subtype.ext h))
    · simp
  · rename_i no
    exact sum_eq_zero (fun s _=>zero s (fun eq=>no (eq ▸ s.property)))

instance (b j:ℕ) : FiniteDimensional K (box K b j) :=
  Module.Finite.of_injective (readBox b j) (read_injective b j)

theorem box_dimension (b j:ℕ) : finrank K (box K b j)=(positions b j).card := by
  classical
  have onto : Function.Surjective (readBox (K:=K) b j) := by
    intro f
    have member:pack b j f∈box K b j := by
      intro l i no;rw [pack_coeff,dite_eq_right no]
    refine ⟨⟨_,member⟩,?_⟩
    funext s
    change ((pack b j f).coeff s.val.1).coeff s.val.2=_
    rw [pack_coeff,dite_eq_left s.property]
  have eq:=LinearEquiv.ofBijective (readBox (K:=K) b j) ⟨read_injective b j,onto⟩
  simpa using eq.finrank_eq

theorem mem_box {P:Plane K} {b j:ℕ} (nz:P≠0) :
    P∈box K b j ↔ totalJet P<b ∧ P.natDegree<j := by
  constructor
  · intro inside
    have top₁ : P.coeff P.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
    have top₂ : (P.coeff P.natDegree).coeff (P.coeff P.natDegree).natDegree≠0 := by
      rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr top₁
    have atTop := position.mp (show (_,_)∈positions b j from by by_contra no;exact top₂ (inside _ _ no))
    have bound:totalJet P≤b-1 := (totalJet_le _ _).mpr (by
      intro l i ne
      have hit := position.mp (show (l,i)∈positions b j from by by_contra no;exact ne (inside l i no))
      omega)
    exact ⟨by omega,atTop.1⟩
  · rintro ⟨total,slope⟩ l i no
    by_contra ne
    have sum := (totalJet_le P _).mp le_rfl l i ne
    have active:P.coeff l≠0 := by intro eq;exact ne (by rw [eq,coeff_zero])
    have top:=le_natDegree_of_ne_zero active
    exact no (position.mpr ⟨by omega,by omega⟩)

private def restriction (A B:K[X]) (j:ℕ) : Plane K →ₗ[K] K[X] where
  toFun Q:= ∑ i∈range j,Q.coeff i*B^i*A^(j-1-i)
  map_add' := by intro P Q;simp [add_mul,sum_add_distrib]
  map_smul' := by intro r P;simp [Finset.smul_sum]

private theorem restriction_eq (A B:K[X]) {Q:Plane K} {j:ℕ} (hj:Q.natDegree<j) :
    restriction A B j Q=TerminalProjection.cleared A B Q (j-1) := by
  rw [TerminalProjection.cleared,Q.sum_over_range' (fun _=>by simp) j hj]
  rfl

#print axioms box_dimension
#print axioms mem_box

private theorem restriction_zero (G:Row K) (gp:G.primitive) {P:Plane K} {j:ℕ}
    (cap:P.natDegree<j) (dv:G.polynomial∣P) : restriction G.a G.b j P=0 := by
  rw [restriction_eq G.a G.b cap]
  let L:=FractionRing K[X]
  let f:=algebraMap K[X] L
  have inj:=IsFractionRing.injective K[X] L
  have den:f G.a≠0 := (map_ne_zero_iff _ inj).mpr gp.1
  let t:=f G.b/f G.a
  have eq : f G.a*t=f G.b := by dsimp [t];field_simp
  apply inj
  rw [map_zero,TerminalProjection.map_cleared f _ _ _ eq _ _ (by omega)]
  obtain ⟨q,rfl⟩:=dv
  have root:eval₂ f t G.polynomial=0 := by simp [Row.polynomial,eq]
  rw [eval₂_mul,root,zero_mul,mul_zero]

private theorem mem_quotient_box {G:Row K} (gp:G.primitive) {Q:Plane K} {b j:ℕ}
    (mem:G.polynomial*Q∈box K b j) : Q∈box K (b-G.graphDegree) (j-1) := by
  by_cases z:Q=0
  · rw [z];exact (box ..).zero_mem
  obtain ⟨first,second⟩ := (mem_box (mul_ne_zero (G.polynomial_ne gp) z)).mp mem
  rw [totalJet_mul (G.polynomial_ne gp) z,G.total_polynomial gp] at first
  rw [natDegree_mul (G.polynomial_ne gp) z,G.slope_degree gp] at second
  exact (mem_box z).mpr ⟨by omega,by omega⟩

private theorem mem_product_box {G:Row K} (gp:G.primitive) {Q:Plane K} {b j:ℕ}
    (mem:Q∈box K (b-G.graphDegree) (j-1)) : G.polynomial*Q∈box K b j := by
  by_cases z:Q=0
  · rw [z,mul_zero];exact (box ..).zero_mem
  obtain ⟨first,second⟩ := (mem_box z).mp mem
  apply (mem_box (mul_ne_zero (G.polynomial_ne gp) z)).mpr
  rw [totalJet_mul (G.polynomial_ne gp) z,G.total_polynomial gp,
    natDegree_mul (G.polynomial_ne gp) z,G.slope_degree gp]
  exact ⟨by omega,by omega⟩


private theorem effective_slope {Q:Plane K} {b j:ℕ} (bp:0<b) (jp:0<j) (h:Q∈box K b j) :
    Q.natDegree < min b j := by
  by_cases z:Q=0
  · simp only [z,natDegree_zero];exact lt_min bp jp
  have ⟨bt,sj⟩ := (mem_box z).mp h
  have ne:Q.coeff Q.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr z
  have le:=(totalJet_le Q _).mp le_rfl Q.natDegree (Q.coeff Q.natDegree).natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
  exact lt_min (by omega) sj

private theorem range_slice {G:Row K} (gp:G.primitive) (b j:ℕ) (bp:0<b) (jp:0<j) :
    finrank K ((restriction G.a G.b (min b j)).domRestrict (box K b j)).range ≤
      (positions b j).card - (positions (b-G.graphDegree) (j-1)).card := by
  classical
  let V:=box K b j
  let T:=box K (b-G.graphDegree) (j-1)
  have finiteV : FiniteDimensional K ↥V := by dsimp [V]; infer_instance
  let p:V→ₗ[K]K[X]:=(restriction G.a G.b (min b j)).comp V.subtype
  let mult: T →ₗ[K] V :=
    (((Algebra.lmul K (Plane K) G.polynomial).comp T.subtype).codRestrict V (fun q=>mem_product_box gp q.property))
  let inKer:T→ₗ[K]p.ker:=mult.codRestrict _ (by
    intro q
    change restriction G.a G.b (min b j) (G.polynomial*q.val)=0
    exact restriction_zero G gp (effective_slope bp jp (mem_product_box gp q.property)) (dvd_mul_right ..))
  have inject: Function.Injective inKer := by
    intro x y eq
    exact Subtype.ext (mul_left_cancel₀ (G.polynomial_ne gp)
      (congrArg (fun z:p.ker=>(z.val:Plane K)) eq))
  have finiteK : FiniteDimensional K ↥p.ker := Module.Finite.of_injective p.ker.subtype p.ker.subtype_injective
  have size:=LinearMap.finrank_le_finrank_of_injective inject
  have rank:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥V) (V₂:=K[X]) p
  change finrank K T≤finrank K p.ker at size
  change finrank K p.range+finrank K p.ker=finrank K V at rank
  change finrank K p.range≤_
  rw [show finrank K T=(positions (b-G.graphDegree) (j-1)).card from box_dimension ..] at size
  rw [show finrank K V=(positions b j).card from box_dimension ..] at rank
  omega

private theorem divisible_dimension (U:Submodule K K[X]) (D:K[X]) (dn:D≠0) (length:ℕ)
    (div:∀P∈U,D∣P) (cap:∀P∈U,P≠0 → P.natDegree<length) :
    finrank K U≤length-D.natDegree := by
  let T:=U.comap (Algebra.lmul K K[X] D)
  let mult:T→ₗ[K]U:=((Algebra.lmul K K[X] D).comp T.subtype).codRestrict U (fun q=>q.property)
  have bij:Function.Bijective mult := by
    constructor
    · intro x y eq;exact Subtype.ext (mul_left_cancel₀ dn (congrArg Subtype.val eq))
    · intro p
      obtain ⟨q,eq⟩:=div p.val p.property
      exact ⟨⟨q,by change D*q∈U;rw [←eq];exact p.property⟩,Subtype.ext eq.symm⟩
  let L:=length-D.natDegree
  have sub:T≤degreeLT K L := by
    intro q hq
    by_cases zero:q=0
    · rw [zero];exact (degreeLT K L).zero_mem
    have paid:=cap (D*q) hq (mul_ne_zero dn zero)
    rw [natDegree_mul dn zero] at paid
    apply (mem_degreeLT).mpr
    rw [degree_eq_natDegree zero,Nat.cast_lt]
    dsimp [L];omega
  rw [←(LinearEquiv.ofBijective mult bij).finrank_eq]
  apply (Submodule.finrank_mono sub).trans
  have eq:finrank K (degreeLT K L)=L := by simpa using (degreeLTEquiv K L).finrank_eq
  exact eq.le

/-- Number of independent restrictions remaining after the n independent
ordinate conditions, in an exclusive (b,j) box. -/
def imageAllowance (b j a n k:ℕ) := b+(a-1)*min (b-1) (j-1) - n*k

private theorem restricted_range {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀ y∈ys,G.err v y=0) (b j k:ℕ) (bp:0<b) (jp:0<j)
    (V:Submodule K (Plane K)) (sub:V≤box K b j)
    (contact:∀ (Q:Plane K),Q∈V → ∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    finrank K ((restriction G.a G.b (min b j)).domRestrict V).range ≤ imageAllowance b j G.graphDegree ys.card k := by
  classical
  let p:V→ₗ[K] K[X]:=(restriction G.a G.b (min b j)).comp V.subtype
  let d:K[X]:=(∏ y∈ys,(Polynomial.X-C y))^k
  have nz:d≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun y _=>X_sub_C_ne_zero y))
  have dn:d.natDegree=ys.card*k := by
    dsimp [d];rw [natDegree_pow,natDegree_prod _ _ (fun y _=>X_sub_C_ne_zero y)]
    simp [Nat.mul_comm]
  let n:=b+(G.graphDegree-1)*min (b-1) (j-1)
  change finrank K p.range≤n-ys.card*k
  rw [←dn]
  apply divisible_dimension p.range d nz n
  · rintro _ ⟨Q,rfl⟩
    have fit:=effective_slope bp jp (sub Q.property)
    change d∣restriction G.a G.b (min b j) Q.val
    rw [restriction_eq G.a G.b fit]
    apply TerminalProjection.all_sheets G.a G.b _ ys v _ k (by omega)
    intro y hy
    have hit:=sub_eq_zero.mp (graph y hy)
    have regular:G.a.eval y≠0 := by
      intro zero
      change G.a.eval y*v y=G.b.eval y at hit
      obtain ⟨l,w,bz⟩:=gp.2
      have test:=congrArg (eval y) bz
      simp [←hit,zero] at test
    exact ⟨regular,hit,contact Q.val Q.property y hy⟩
  · rintro _ ⟨Q,rfl⟩ pn
    have qn:Q.val≠0:=by intro z;apply pn;change restriction G.a G.b (min b j) Q.val=0;rw [z,map_zero]
    obtain ⟨bt,sj⟩ := (mem_box qn).mp (sub Q.property)
    have fit := effective_slope bp jp (sub Q.property)
    change (restriction G.a G.b (min b j) Q.val).natDegree<n
    rw [restriction_eq G.a G.b fit]
    have width:=TerminalProjection.ordinate_width G.a G.b Q.val ((min b j)-1) G.graphDegree (b-1)
      (by omega) (by unfold Row.graphDegree;omega) (by unfold Row.graphDegree;omega)
      (le_max_right ..) (fun i hi=>by
        have ne:=mem_support_iff.mp hi
        have bh:=(totalJet_le Q.val _).mp le_rfl i (Q.val.coeff i).natDegree
          (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
        omega)
    dsimp [n];rw [show min (b-1) (j-1)=min b j-1 by omega];omega

/-- Rank gained by successively restricting to the same graph. The two
shape arguments are exclusive lengths. -/
def gain (a n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_=>0
  | k+1,b,j=>
    if b=0 ∨ j=0 then 0 else
      (positions b j).card - (positions (b-a) (j-1)).card - imageAllowance b j a n (k+1) +
        gain a n k (b-a) (j-1)

/-- The recurrence bounds any subspace of the actual contact kernel, over
any field. Thus the choices of slope and chart at the selected ordinates
do not enter the numerical rank receipt. -/
theorem gain_bound {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀ y∈ys,G.err v y=0) (k b j:ℕ) (V:Submodule K (Plane K))
    (sub:V≤box K b j) (contact:∀ Q∈V,∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    finrank K V + gain G.graphDegree ys.card k b j ≤ (positions b j).card := by
  classical
  have basic := (Submodule.finrank_mono sub).trans_eq (box_dimension b j)
  induction k generalizing b j V with
  | zero => simpa [gain] using basic
  | succ k ih =>
    by_cases empty : b=0 ∨ j=0
    · simpa [gain,empty] using basic
    have bp:0<b:=by omega
    have jp:0<j:=by omega
    let a:=G.graphDegree
    let cut:=restriction G.a G.b (min b j)
    let f:=cut.domRestrict V
    let T:Submodule K (Plane K):=(V ⊓ cut.ker).comap (Algebra.lmul K (Plane K) G.polynomial)
    have fit:T≤box K (b-a) (j-1) := by
      intro Q h
      exact mem_quotient_box gp (sub h.1)
    have newContact : ∀ Q∈T,∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k := by
      intro Q h y hy
      have hit:=sub_eq_zero.mp (graph y hy)
      have reg:G.a.eval y≠0 := by
        intro z
        change G.a.eval y*v y=G.b.eval y at hit
        obtain ⟨l,w,bz⟩:=gp.2
        have bad:=congrArg (eval y) bz
        simp [←hit,z] at bad
      exact PadeJetOrder.strip G.a G.b Q y (v y) k reg hit (contact _ h.1 y hy)
    let mult:T→ₗ[K]V:=((Algebra.lmul K (Plane K) G.polynomial).comp T.subtype).codRestrict V
      (fun q=>q.property.1)
    let into:T→ₗ[K]f.ker:=mult.codRestrict _ (fun q=>q.property.2)
    have bij:Function.Bijective into := by
      constructor
      · intro x y eq
        exact Subtype.ext (mul_left_cancel₀ (G.polynomial_ne gp) (congrArg (fun z:f.ker=>(z.val:Plane K)) eq))
      · intro p
        have div:G.polynomial∣(p.val:Plane K) := by
          by_contra nd
          have hj:=effective_slope bp jp (sub p.val.property)
          have no:=TerminalProjection.nonzero_of_avoids G.a G.b (p.val:Plane K) (min b j-1)
            (by omega) gp.1 (G.polynomial_primitive gp) nd
          apply no
          rw [←restriction_eq G.a G.b hj]
          exact p.property
        obtain ⟨q,eq⟩:=div
        have qt:q∈T := by
          change G.polynomial*q∈V ⊓ cut.ker
          rw [←eq]
          exact ⟨p.val.property,p.property⟩
        exact ⟨⟨q,qt⟩,Subtype.ext (Subtype.ext eq.symm)⟩
    have kerRank:finrank K T=finrank K f.ker := (LinearEquiv.ofBijective into bij).finrank_eq
    have finV : FiniteDimensional K ↥V := Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
    have dim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥V) (V₂:=K[X]) f
    have imageFits : f.range≤(cut.domRestrict (box K b j)).range := by
      rintro _ ⟨x,rfl⟩;exact ⟨⟨x.val,sub x.property⟩,rfl⟩
    have slice:finrank K f.range≤(positions b j).card-(positions (b-a) (j-1)).card :=
      (Submodule.finrank_mono imageFits).trans (range_slice gp b j bp jp)
    have roots:=restricted_range gp ys v graph b j (k+1) bp jp V sub contact
    change finrank K f.range ≤ imageAllowance b j a ys.card (k+1) at roots
    have previous:=ih (b-a) (j-1) T fit newContact
      ((Submodule.finrank_mono fit).trans_eq (box_dimension (b-a) (j-1)))
    have contain : positions (b-a) (j-1) ⊆ positions b j := by
      rintro ⟨l,i⟩ h
      have h':=position.mp h
      exact position.mpr ⟨by omega,by omega⟩
    have count:=card_le_card contain
    rw [gain,ite_eq_right empty]
    change finrank K V+((positions b j).card-(positions (b-a) (j-1)).card-
      imageAllowance b j a ys.card (k+1)+gain a ys.card k (b-a) (j-1))≤_
    change finrank K T+gain a ys.card k (b-a) (j-1)≤_ at previous
    omega

#print axioms gain_bound
end
end Research6966.PadeRank

end ZMerged_R6966ProofPadeRank
