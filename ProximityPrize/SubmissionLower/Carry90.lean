import ProximityPrize.SubmissionLower.Solve14Middle

/-! A selected family of components and the restriction used for the next cut
draw on the same degree. Lift the two lower bounds through multiplication
by an element of the restricted ideal which avoids the selected primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6979.Part23
variable {k R:Type*} [Field k] [CommRing R] [Algebra k R]
theorem carry90 {F:Slices k R} {I J:Ideal R} {d:ℕ} {b:ℝ} {g:R}
    (hi:Upper F I d b) (le:I≤J) (hg:g∈J) :
    Upper F (Proof04.sat g I) d (b - delta F J d):=by
  intro x hx
  rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
  suffices Upper F J d (b-x) from this.delta_le
  intro y hy
  rw [le_sub_iff_add_le]
  apply hi
  obtain ⟨hx0,c,hc⟩:=hx
  obtain ⟨hy0,a,ha⟩:=hy
  obtain ⟨e,he⟩:=F.shift g
  have h1:I ⊔ Ideal.span {g}≤J:=sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h2:I.colon {g} ≤ Proof04.sat g I:=by
    intro z hz
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm] at hz
    exact Proof04.mem_sat.mpr ⟨1,by simpa using hz⟩
  refine ⟨add_nonneg hy0 hx0,a+c+e,fun n=>?_⟩
  have yb : H F J (n+a) ≤ H F (I ⊔ Ideal.span {g}) (n+(a+c)+e):=
    (H_mono F J (by omega : n+a≤n+(a+c)+e)).trans (sliceRank_antitone h1 _)
  have xb : H F (Proof04.sat g I) (n+c) ≤ H F (I.colon {g}) (n+(a+c)):=
    (H_mono F _ (by omega : n+c≤n+(a+c))).trans (sliceRank_antitone h2 _)
  rw [add_mul,←Nat.add_assoc n (a+c) e]
  refine (add_le_add (ha n) (hc n)).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.add_le_add yb xb).trans (H_step F I g he (n+(a+c)))) (Nat.cast_nonneg _)
end Koala6979.Part23

namespace Koala6979.Solve14
open Finset
open scoped Classical
open P1 (K)
open K1_13 (Row)
open K1_13_6 (GenericField)
open Part23 (Upper Slices delta)
variable [regime87 : ContactRegime87] {s:Scalar} {Δ Γ:Labels} {F:Row 4} {x:Five} {L:Submodule GenericField Five}

theorem face_marks90 (hd:∀ a∈Δ, openCoord F ∉ point s a):
    face F x ≤ atMarks Δ (pts s) (raw F x):=by
  refine sup_le ?_ (le_sup_right.trans (le_atMarks _ _ _))
  exact (sat_le_atMarks Δ (pts s) (openCoord F)
    (Part23.pairIdeal (lifted F) (derived F)) hd).trans
    (atMarks_mono Δ (pts s) le_sup_left)

theorem avoid90 (hd:∀ a∈Δ, openCoord F ∉ point s a)
    (ha:Δ ⊆ Γ \ first s Γ F x L) :
    ∃ z ∈ atMarks Δ (pts s) (raw F x), ∀ P,(face F x).IsMinimalPrime P → common L P → z∉P:=by
  let J := atMarks Δ (pts s) (raw F x)
  apply choose_test (J.restrictScalars GenericField) (face F x) (common L)
  intro P hp hc
  by_contra! h
  have sub:J≤P:=fun y hy=>h y hy
  letI:Infinite GenericField:=
    Infinite.of_injective _ (IsFractionRing.injective (Polynomial K1_13.Geom) GenericField)
  let W:=P.restrictScalars GenericField
  let bad (a:↥Δ) := (point s a.val).restrictScalars GenericField |>.comap W.subtype
  have proper (a:↥Δ):bad a ≠ ⊤:=by
    intro eq
    have le:P ≤ point s a.val:=by
      intro y hy
      have hy':(⟨y,hy⟩:W) ∈ bad a:=by rw [eq]; exact Submodule.mem_top
      exact hy'
    obtain ⟨h₁,h₂⟩:=mem_sdiff.mp (ha a.property)
    exact h₂ (mem_filter.mpr ⟨h₁,P,hp,hc,le⟩)
  obtain ⟨u,hu⟩:=Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  have hsat:Proof04.sat u.val J≤J:=by
    apply (sat_le_atMarks Δ (pts s) u.val J (fun a h=>hu ⟨a,h⟩)).trans
    intro y hy
    refine (mem_atMarks Δ (pts s)).mpr ?_
    intro a h
    have hh:=(mem_atMarks Δ (pts s)).mp hy a h
    dsimp only [J] at hh
    rwa [atMarks_map Δ (pts s) _ h] at hh
  have hh : (Proof04.sat u.val J).IsMinimalPrime P:=
    ⟨⟨hp.isPrime,hsat.trans sub⟩,fun _ hq=>hp.2 ⟨hq.1,
      (face_marks90 hd).trans ((Proof04.le_sat _ _).trans hq.2)⟩⟩
  exact Proof04.sat_minimal_avoids hh u.property
end Koala6979.Solve14
end
