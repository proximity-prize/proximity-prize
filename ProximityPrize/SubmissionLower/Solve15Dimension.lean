import ProximityPrize.SubmissionLower.Solve15Order

/-! Order allocation on a native surface. Dimension is the degree of
the affine Hilbert polynomial, as in Proof06.Pair.dim. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve15
noncomputable section
open MvPolynomial Finset
open Koala6978.Jet4.AlgGeo (cycleLength cycleWeight)
open scoped Classical

variable {k:Type*} [Field k] {d:ℕ}
  {P U C M:Ideal (Part23.Jets k d)} {x y:Part23.Jets k d}

abbrev dim (P:Ideal (Part23.Jets k d)):= (affineHilbertPolynomial P).natDegree

theorem dim_drop (hp:P.IsPrime) (hu:U.IsPrime) (lt:P < U) :
    dim U < dim P:=by
  letI:=hp
  letI:=hu
  obtain ⟨z,hz,hz'⟩:=SetLike.exists_of_lt lt
  obtain ⟨Q,hq,hqu⟩:=Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨lt.le,hz⟩)
  have l:=principalCut_natDegree_affineHilbertPolynomial_add_one hz' hq
  have h:=natDegree_affineHilbertPolynomial_le_of_le hqu
  unfold dim
  omega

theorem dim_closed (M:Ideal (Part23.Jets k d)) (hm:M.IsMaximal):dim M = 0:=by
  letI:=hm
  letI:Field (Part23.Jets k d ⧸ M):=Ideal.Quotient.field M
  apply natDegree_affineHilbertPolynomial_eq_zero_iff.mpr
  exact finite_of_finite_type_of_isJacobsonRing k (Part23.Jets k d ⧸ M)

theorem closed_cut (hc:C.IsPrime) (hd:dim C = 1) (hm:M.IsPrime)
    (h:C ≤ M) (hy:y ∉ C) (hy' :y ∈ M) :
    (cut C y).IsMinimalPrime M:=by
  refine ⟨⟨hm,cut_le.mpr ⟨h,hy'⟩⟩,?_⟩
  intro Q hq hqm
  by_contra bad
  have lo:=dim_drop hq.1 hm (lt_of_le_not_ge hqm bad)
  have hi:=dim_drop hc hq.1 (lt_of_le_not_ge (le_sup_left.trans hq.2)
    (fun e => hy (e (hq.2 (here _ _)))))
  omega

theorem curve_dim (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P)
    (hc: (cut P x).IsMinimalPrime C):dim C = 1:=by
  letI:=hp
  have hh:=principalCut_natDegree_affineHilbertPolynomial_add_one hx hc
  unfold dim at hd ⊢
  omega

theorem branch_pure (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P)
    (hm:M.IsPrime) (hc:C.IsPrime) (h:cut P x ≤ C) (lt:C < M) :
    (cut P x).IsMinimalPrime C:=by
  letI:=hc
  obtain ⟨Q,hq,hqc⟩:=Ideal.exists_minimalPrimes_le h
  have e:Q = C:=by
    by_contra ne
    have hq' :=curve_dim hp hd hx hq
    have h₁:=dim_drop hq.isPrime hc (lt_of_le_of_ne hqc ne)
    have h₂:=dim_drop hc hm lt
    omega
  exact e ▸ hq

/-- Distribute an actual ambient order modulo P to local orders on its
minimal curves. Off-mark components receive zero. The bound on each
allocated order works for every proper last section through M. -/
theorem allocate [Infinite k] (V:Part23.Slices k (Part23.Jets k d))
    (hp:P.IsPrime) (hd:dim P = 2) (hx:x ∉ P) {r:ℕ} (hr:0 < r)
    (hm:M.IsMaximal) (hpm:P ≤ M) (ord:x ∈ M^r ⊔ P) :
    ∃ n:Ideal (Part23.Jets k d) → ℕ,
      r ≤ ∑ C ∈ (cut P x).minimalPrimesFinset,cycleWeight (cut P x) C * n C ∧
      ∀ C ∈ (cut P x).minimalPrimesFinset,0 < n C → C < M ∧ C ≤ M ∧
        ∀ y:Part23.Jets k d,y ∉ C → y ∈ M →
          (cut C y).IsMinimalPrime M ∧ n C ≤ cycleWeight (cut C y) M:=by
  letI:=hm.isPrime
  let J:=cut P x
  let T:=branches J M
  have ht (C) (hc:C ∈ T):J.IsMinimalPrime C ∧ C ≤ M:=branch_mem.mp hc
  have hlt (C) (hc:C ∈ T):C < M:=by
    have one:=curve_dim hp hd hx (ht C hc).1
    refine lt_of_le_of_ne (ht C hc).2 ?_
    intro e
    rw [e,dim_closed M hm] at one
    omega
  have proper (C) (hc:C ∈ T) (t) (h:t ∈ M) (h' :t ∉ C) :
      (cut C t).IsMinimalPrime M:=
    closed_cut (ht C hc).1.isPrime (curve_dim hp hd hx (ht C hc).1)
      hm.isPrime (ht C hc).2 h' h
  obtain ⟨y,hy,choose⟩:=common_minimum V M T hlt proper
  have xm:x ∈ M:= (sup_le (Ideal.pow_le_self hr.ne') hpm) ord
  have jm:J ≤ M:=cut_le.mpr ⟨hpm,xm⟩
  have ny:y ∉ P:=by
    obtain ⟨C,hc,hcm⟩:=Ideal.exists_minimalPrimes_le jm
    exact fun h => (choose C (branch_mem.mpr ⟨hc,hcm⟩)).1 (hc.le (Ideal.mem_sup_left h))
  obtain ⟨U,hu,hum⟩:=Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨hpm,hy⟩)
  have du:=curve_dim hp hd ny hu
  have ul:U < M:=lt_of_le_of_ne hum (by
    intro e
    rw [e,dim_closed M hm] at du
    omega)
  have nu:x ∉ U:=by
    intro h
    have ju:J ≤ U:=cut_le.mpr ⟨le_sup_left.trans hu.le,h⟩
    have mem:U ∈ T:=branch_mem.mpr
      ⟨branch_pure hp hd hx hm.isPrime hu.isPrime ju ul,hum⟩
    exact (choose U mem).1 (hu.le (here _ _))
  have last:=closed_cut hu.isPrime du hm.isPrime hum nu xm
  obtain ⟨c,up⟩:=local_upper V M J y
    (fun _ ha h l => branch_pure hp hd hx hm.isPrime ha h l)
    (fun C hc => proper C hc y hy (choose C hc).1)
  let m (C):=cycleWeight (cut C y) M
  let bill:= ∑ C ∈ T,cycleWeight J C * m C
  have lo:r ≤ bill:=by
    have h: (c+1)*r ≤ c+(c+1)*bill:=
      ENat.natCast_le_natCast.mp
        ((local_lower hp ny hu.isPrime hu.le nu last ord (c+1)).trans (up (c+1)))
    by_contra! e
    have h' := (Nat.mul_le_mul_left (c+1) (show bill+1 ≤ r from e)).trans h
    rw [Nat.mul_add,mul_one] at h'
    omega
  refine ⟨fun C => if C ≤ M then m C else 0,?_,?_⟩
  · change r ≤ ∑ C ∈ J.minimalPrimesFinset,cycleWeight J C * (if C ≤ M then m C else 0)
    simpa only [bill,T,branches,sum_filter,mul_ite,mul_zero] using lo
  · intro C hc pos
    have l:C ≤ M:=by
      by_contra e
      simp only [if_neg e] at pos
      omega
    have mem:C ∈ T:=branch_mem.mpr ⟨Ideal.mem_minimalPrimesFinset.mp hc,l⟩
    simp only [if_pos l]
    exact ⟨hlt C mem,l,fun t hn ht' => ⟨proper C mem t ht' hn,(choose C mem).2 t ht' hn⟩⟩

end
end Koala6979.Solve15
