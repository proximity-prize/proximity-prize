import ProximityPrize.SubmissionLower.Solve14Bank
import ProximityPrize.SubmissionLower.Solve14Cuts

/-!
# The last charge in the early graph calculation

At a residual label no common surface of the short prefix and no
common curve of the long prefix passes through the mark. Two finite
avoidance arguments isolate all residual marks at once. The previous
two costs can use different equations from the ones chosen here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Geom Row extend)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (jetPoint5)
open Proof04 (up chartSlices R₀At sectionCap)
open Part23 (five Slices Upper)
variable {s:Scalar} {Δ Γ:Labels} {F:Row 4} {u:Three} {b j:ℕ} {w:I → K}

theorem point_prime (s:Scalar) (a:K): (point s a).IsPrime:=RingHom.ker_isPrime _

theorem height_le_dim {n:ℕ} {k:Type} [Field k] (y:Fin n → k) :
    (rational y).height ≤ n:=by
  let c:=fun i:Fin n => (MvPolynomial.X i - MvPolynomial.C (y i):Part23.Jets k n)
  let T:=univ.image c
  let J:=Ideal.span (↑T:Set (Part23.Jets k n))
  let π:=Ideal.Quotient.mk J
  have hi (i:Fin n):c i ∈ J:=
    Ideal.subset_span (show c i ∈ T from mem_image_of_mem _ (mem_univ i))
  have he: (π.comp MvPolynomial.C).comp (MvPolynomial.eval y) = π:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      have hh:=Ideal.Quotient.eq_zero_iff_mem.mpr (hi i)
      unfold c at hh
      rw [map_sub,sub_eq_zero] at hh
      simpa [π] using hh.symm
  have hm:J.IsMinimalPrime (rational y):=by
    refine ⟨⟨rational_prime y,Ideal.span_le.mpr ?_⟩,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp (show x ∈ T from hx)
      simp [rational,RingHom.mem_ker,c]
    · intro P hP _
      refine le_trans ?_ hP.2
      intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hz:MvPolynomial.eval y x = 0:=RingHom.mem_ker.mp hx
      exact (RingHom.congr_fun he x).symm.trans (by rw [RingHom.comp_apply,hz,map_zero])
  have ht: (↑T:Set (Part23.Jets k n)).ncard ≤ n:=by
    rw [Set.ncard_coe_finset]
    exact card_image_le.trans (by simp)
  exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span T.finite_toSet hm).trans
    (by exact_mod_cast ht)

theorem point_height (s:Scalar) (a:K): (point s a).height ≤ 5:=by
  have hh:=height_le_dim (jetPoint5 (extend (s a)))
  norm_num only [Nat.cast_ofNat] at hh
  exact hh

theorem grow {P Q:Ideal Five} (hp:P.IsPrime) (hq:Q.IsPrime)
    {n:ℕ} (h: (n:ℕ∞) ≤ P.height) (hlt:P < Q) :
    ((n+1:ℕ):ℕ∞) ≤ Q.height:=by
  letI:=hp
  letI:=hq
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add h le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem choose_test (L:Submodule GenericField Five) (J:Ideal Five)
    (prop:Ideal Five → Prop)
    (ex: ∀ P,J.IsMinimalPrime P → prop P → ∃ x ∈ L,x ∉ P) :
    ∃ x ∈ L,∀ P,J.IsMinimalPrime P → prop P → x ∉ P:=by
  letI:Infinite GenericField:=
    Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
  let T:=J.minimalPrimesFinset.filter prop
  let bad: ↥T → Submodule GenericField L:=
    fun P => (P.val.restrictScalars GenericField).comap L.subtype
  have proper (P: ↥T):bad P ≠ ⊤ :=by
    intro e
    obtain ⟨hP,hp⟩:=mem_filter.mp P.property
    obtain ⟨x,hx,hnot⟩:=ex _ (Ideal.mem_minimalPrimesFinset.mp hP) hp
    have h: (⟨x,hx⟩:L) ∈ bad P:=by rw [e]; exact Submodule.mem_top
    exact hnot h
  obtain ⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  exact ⟨x.val,x.property,fun P hP hp =>
    hx ⟨P,mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hP,hp⟩⟩⟩

/-- Cost and common vanishing are imposed on the entire linear system. -/
structure Tests (V:Slices GenericField Five) (s:Scalar) (Δ:Labels)
    (L:Submodule GenericField Five) (p:ℕ):Prop where
  cost: ∀ x ∈ L,Step V p x
  vanish: ∀ x ∈ L,∀ a ∈ Δ,x ∈ point s a

theorem Tests.mono {V:Slices GenericField Five} {L:Submodule GenericField Five}
    {p:ℕ} (t:Tests V s Γ L p) (sub:Δ ⊆ Γ):Tests V s Δ L p:=
  ⟨t.cost,fun x hx a ha => t.vanish x hx a (sub ha)⟩

/-- A common surface and a common curve are excluded on the full graph.
A curve may lie inside a surface of the lower equation. -/
structure Residual (s:Scalar) (Δ:Labels) (F:Row 4)
    (L W:Submodule GenericField Five):Prop where
  short: ∀ a ∈ Δ,∀ P:Ideal Five,P.IsPrime → graph F ≤ P → P.height = 3 →
    P ≤ point s a → ∃ x ∈ L,x ∉ P
  long: ∀ a ∈ Δ,∀ P:Ideal Five,P.IsPrime → graph F ≤ P → 4 ≤ P.height →
    P < point s a → ∃ y ∈ W,y ∉ P

theorem section_contains_graph (F:Row 4) (u:Three):graph F ≤ sectionOf F u:=by
  intro x hx
  obtain ⟨n,hn⟩:=Proof04.mem_sat.mp hx
  exact Proof04.mem_sat.mpr ⟨n,Ideal.mem_sup_left hn⟩

theorem Through.section_le {a:K} (h:Through s F u a) :
    sectionOf F u ≤ point s a:=by
  obtain ⟨P,hP,hsub⟩:=h.2.2.2
  exact (Ideal.mem_minimalPrimesFinset.mp hP).le.trans hsub

theorem isolate {hb:2 ≤ b} {hj:3 ≤ j}
    (geo:Geometry F u hb hj) (inc: ∀ a ∈ Δ,Through s F u a)
    {L W:Submodule GenericField Five} (rest:Residual s Δ F L W)
    {p q:ℕ} (hs:Tests (chartSlices GenericField hb hj) s Δ L p)
    (hl:Tests (chartSlices GenericField hb hj) s Δ W q) :
    ∃ x ∈ L,∃ y ∈ W,∀ a ∈ Δ,
      (inter (lifted F) (derived F) (up (up u)) x y).IsMinimalPrime (point s a):=by
  let J:=sectionOf F u
  have ht (P:Ideal Five) (hP:J.IsMinimalPrime P):P.height = 3:=
    (geo.sizes.sectionPrimes P (Ideal.mem_minimalPrimesFinset.mpr hP)).1
  have hg:graph F ≤ J:=section_contains_graph F u
  obtain ⟨x,hx,hx'⟩:=choose_test L J (fun P => ∃ a ∈ Δ,P ≤ point s a)
    (fun P hP ⟨a,ha,h⟩ => rest.short a ha P hP.isPrime (hg.trans hP.le) (ht P hP) h)
  let T:=J ⊔ Ideal.span {x}
  have h4 (Q:Ideal Five) (hQ:T.IsMinimalPrime Q) {a:K} (ha:a ∈ Δ)
      (le:Q ≤ point s a):4 ≤ Q.height:=by
    letI:=hQ.isPrime
    obtain ⟨P,hP,hPQ⟩:=Ideal.exists_minimalPrimes_le (le_sup_left.trans hQ.le:J ≤ Q)
    have lt:P < Q:=lt_of_le_not_ge hPQ (fun h => hx' P hP ⟨a,ha,hPQ.trans le⟩
      (h (hQ.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))))
    exact grow (n:=3) hP.isPrime hQ.isPrime (by rw [ht P hP]; norm_num) lt
  obtain ⟨y,hy,hy'⟩:=choose_test W T (fun Q => ∃ a ∈ Δ,Q < point s a)
    (fun Q hQ ⟨a,ha,h⟩ => rest.long a ha Q hQ.isPrime
      (hg.trans (le_sup_left.trans hQ.le)) (h4 Q hQ ha h.le) h)
  refine ⟨x,hx,y,hy,fun a ha => ?_⟩
  have hJ:J ≤ point s a:= (inc a ha).section_le
  refine ⟨⟨point_prime s a,sup_le (sup_le ((Proof04.le_sat _ _).trans hJ)
    ((Ideal.span_singleton_le_iff_mem _).mpr (hs.vanish x hx a ha)))
    ((Ideal.span_singleton_le_iff_mem _).mpr (hl.vanish y hy a ha))⟩,?_⟩
  intro P hP hPM
  by_contra hn
  have hlt:=lt_of_le_not_ge hPM hn
  have hp:P.IsPrime:=hP.1
  letI:=hp
  have hT:T ≤ P:=sup_le (Proof04.sat_le hp
    (fun h => (inc a ha).2.1 (hPM h)) (le_sup_left.trans (le_sup_left.trans hP.2)))
    (le_sup_right.trans (le_sup_left.trans hP.2))
  obtain ⟨Q,hQ,hQP⟩:=Ideal.exists_minimalPrimes_le hT
  have hQM:=lt_of_le_of_lt hQP hlt
  have hstrict:Q < P:=lt_of_le_not_ge hQP (fun h => hy' Q hQ ⟨a,ha,hQM⟩
    (h (hP.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))))
  have h5:=grow (n:=4) hQ.isPrime hp (h4 Q hQ ha hQM.le) hstrict
  have h6:=grow (n:=5) hp (point_prime s a) h5 hlt
  have bad:=h6.trans (point_height s a)
  norm_num at bad

theorem one_chart (hb:2 ≤ b) (hj:3 ≤ j) :
    (1:Five) ∈ (chartSlices GenericField hb hj).space 0:=by
  apply five.mem_box.mpr
  intro i
  change MvPolynomial.weightedTotalDegree (five.wt i) 1 ≤ _
  rw [← MvPolynomial.C_1,MvPolynomial.weightedTotalDegree_C]
  exact Nat.zero_le _

theorem pay_residual {hb:2 ≤ b} {hj:3 ≤ j}
    (hm:Part19.Messages6979 w Δ s)
    (geo:Geometry F u hb hj) (inc: ∀ a ∈ Δ,Through s F u a)
    {L W:Submodule GenericField Five} (rest:Residual s Δ F L W)
    (hs:Tests (chartSlices GenericField hb hj) s Δ L 139125)
    (hl:Tests (chartSlices GenericField hb hj) s Δ W 146025) :
    (Δ.card:ℝ) ≤ R₀At b j (sectionCap b j) * 139125 * 146025:=by
  obtain ⟨x,hx,y,hy,hmin⟩:=isolate geo inc rest hs hl
  have bound (m:ℕ) (ho: ∀ a ∈ Δ,up (up u) ∈ point s a ^ m):=
    two_tests (m:=m) (one_chart hb hj) geo.lowerUpper
      (by decide:0 < 139125) (by decide:0 < 146025) (hs.cost x hx) (hl.cost y hy)
      (jets_inj hm) (fun a ha => (inc a ha).2.1) hmin ho
  have hh: ∀ a ∈ Δ,up (up u) ∈ point s a ^ contactOrder87:=by
    unfold Through at inc
    generalize (contactOrder87:ℕ) = n at inc ⊢
    exact fun a ha => (inc a ha).2.2.1
  generalize he: (contactOrder87:ℕ) = m at hh
  have h:=bound m hh
  rw [← he] at h
  rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] at h <;> norm_num only [Nat.cast_ofNat] at h <;> linarith only [h]

end
end Koala6979.Solve14
