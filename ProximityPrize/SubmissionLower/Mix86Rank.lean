import ProximityPrize.SubmissionLower.R6966ProofPadeCutoff
namespace Research6966.Mix86
open Polynomial Finset Module
open PadeRank (Plane box)
open scoped Polynomial
set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1400000
noncomputable section
variable {K:Type*} [Field K]

/-- Multiplication identifies a space of polynomial multiples with a subspace
in the shorter coefficient box. This is the basic univariate dimension step. -/
private theorem divide_bound (U:Submodule K K[X]) (D:K[X]) (dn:D≠0) (length:ℕ)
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

private theorem top_dvd (Q:Plane K) (j:ℕ) (top:Q.natDegree≤j)
    (y v:K) (k:ℕ) (atPoint:Q∈TerminalProjection.fibrePoint y v ^ k) :
    (Polynomial.X-C y)^(k-j) ∣ Q.coeff j := by
  have div:=(PadeJetOrder.point_order_iff Q y v k).mp atPoint j
  rcases top.eq_or_lt with h|h
  · subst j
    rw [←natDegree_taylor Q (C v),coeff_natDegree,leadingCoeff_taylor,natDegree_taylor] at div
    rw [coeff_natDegree]
    exact div
  · rw [coeff_eq_zero_of_natDegree_lt h]
    exact dvd_zero _

private def cut (j:ℕ) : Plane K →ₗ[K] K[X] where
  toFun Q:=Q.coeff j
  map_add' := by intro P Q;exact coeff_add _ _ _
  map_smul' := by intro r P;simp

private theorem top_bound (V:Submodule K (Plane K)) (b j k r:ℕ) (s off:Finset K) (v:K→K)
    (dis:Disjoint s off) (sub:V≤box K b (j+1))
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r) :
    finrank K ((cut j).domRestrict V).range ≤ b-j-s.card*(k-j)-off.card*(r-j) := by
  classical
  let d (y:K):= if y∈s then k-j else r-j
  let D:=∏ y∈s∪off,(Polynomial.X-C y)^(d y)
  have dn (y:K): (Polynomial.X-C y)^(d y)≠0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have Dn : D≠0:=prod_ne_zero_iff.mpr (fun y _=>dn y)

  have deg : D.natDegree=s.card*(k-j)+off.card*(r-j) := by
    unfold D
    rw [natDegree_prod _ _ (fun y _=>dn y),sum_union dis]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
    have sa : ∑ y∈s,d y=∑ _y∈s,(k-j) :=
      sum_congr rfl fun y hy=>ite_eq_left hy
    have sb : ∑ y∈off,d y=∑ _y∈off,(r-j) :=
      sum_congr rfl fun y hy=>ite_eq_right (fun h=>disjoint_left.mp dis h hy)
    rw [sa,sb]
    simp
  rw [Nat.sub_sub (b-j),←deg]
  apply divide_bound _ D Dn (b-j)
  · rintro _ ⟨Q,rfl⟩
    change D ∣ Q.val.coeff j
    have top:Q.val.natDegree≤j := by
      by_cases n:Q.val=0
      · simp [n]
      exact Nat.le_of_lt_succ ((PadeRank.mem_box n).mp (sub Q.property)).2
    unfold D
    apply prod_dvd_of_coprime
    · intro a _ c _ ne
      have cp : IsCoprime (Polynomial.X-C a) (Polynomial.X-C c) := pairwise_coprime_X_sub_C Function.injective_id ne
      exact cp.pow
    · intro y hy
      rcases mem_union.mp hy with h|h
      · rw [show d y=k-j from ite_eq_left h]
        exact top_dvd Q.val j top y (v y) k (onS Q.val Q.property y h)
      · rw [show d y=r-j from ite_eq_right (fun z=>disjoint_left.mp dis z h)]
        exact top_dvd Q.val j top y (v y) r (onO Q.val Q.property y h)

  · rintro _ ⟨Q,rfl⟩ pn
    change Q.val.coeff j≠0 at pn
    change (Q.val.coeff j).natDegree<b-j
    have d0 := sub Q.property
    have top : (Q.val.coeff j).coeff (Q.val.coeff j).natDegree≠0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr pn
    have inside:(j,(Q.val.coeff j).natDegree)∈PadeRank.positions b (j+1) := by
      by_contra outside
      exact top (d0 _ _ outside)
    have h := (mem_filter.mp inside).2
    change j+(Q.val.coeff j).natDegree<b at h
    omega

/-- Remove the highest ordinate coefficient successively. On the slice at
index `i` the two groups of points consume independent univariate orders. -/
theorem rank_bound (V:Submodule K (PadeRank.Plane K)) (b j k r:ℕ)
    (s off:Finset K) (v:K→K) (dis:Disjoint s off) (sub:V≤PadeRank.box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r) :
    Module.finrank K V ≤ ∑ i∈Finset.range j,(b-i-s.card*(k-i)-off.card*(r-i)) := by
  induction j generalizing V with
  | zero =>
    exact (Submodule.finrank_mono sub).trans (by
      simp [PadeRank.box_dimension,PadeRank.positions])
  | succ j ih =>
    let f:V→ₗ[K]K[X]:=(cut j).domRestrict V
    let W:=f.ker.map V.subtype
    have le:W≤V:=by
      rintro _ ⟨Q,_,rfl⟩
      exact Q.property
    have fit:W≤box K b j := by
      rintro _ ⟨Q,hq,rfl⟩
      change Q.val∈box K b j
      by_cases n:Q.val=0
      · rw [n]; exact Submodule.zero_mem _
      obtain ⟨bt,jt⟩:=(PadeRank.mem_box n).mp (sub Q.property)
      apply (PadeRank.mem_box n).mpr
      refine ⟨bt,?_⟩
      have vanish : Q.val.coeff j=0:=hq
      by_contra! h
      rw [show j=Q.val.natDegree by omega,coeff_natDegree] at vanish
      exact (leadingCoeff_ne_zero.mpr n) vanish

    have prev:=ih W fit (fun Q h=>onS Q (le h)) (fun Q h=>onO Q (le h))
    have top:=top_bound V b j k r s off v dis sub onS onO
    have finV : FiniteDimensional K ↥V :=
      Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
    rw [sum_range_succ,←LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥V) (V₂:=K[X]) f,add_comm]
    apply Nat.add_le_add _ top
    rw [←Submodule.finrank_map_subtype_eq V f.ker]
    exact prev

end
end Research6966.Mix86

