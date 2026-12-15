import ProximityPrize.SubmissionLower.Bridge6984

set_option autoImplicit false
set_option Elab.async false

/-!
# Middle window at `A = 179594`: drop the height to 34007

`Koala6984.Closing.MidBound` quantifies over `ModelAt 34027` models with
`2400 ≤ overhead` and `deg E ≤ 2863`. For such a model the amplitude degree is
`≤ deg E - overhead ≤ 463`, so its height is at most `2863 + 463 = 3326 ≤ 34007`.
It is therefore also a `ModelAt 34007` model with the same data, and its family transports
field by field.

The band covers 2400 through 2500 and Link08 covers 2501 through 2863.
Both estimates use the height bound 34007 and agreement 179594.
PR 814 lineage credit: gunjoh001, SinatrasC, Meganpark980320, tianhanz.
-/

namespace Koala6984.Middle
noncomputable section

open P1 (K I Words ModelAt FamilyAt MarkAt)
open Koala6984.Closing (H MidBound)

/-- PR 814 window shape (`Koala6979.Part01.WindowBound`) at height 34007, agreement 179594. -/
def Window34007 (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt 34007 u D) (Γ : Finset K),
    FamilyAt 179594 M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

theorem Window34007.mono {lo hi : ℤ} {c d : ℕ} (hw : Window34007 lo hi c) (hcd : c ≤ d) :
    Window34007 lo hi d :=
  fun u D M Γ F hlo hhi => (hw u D M Γ F hlo hhi).trans hcd

/-- The same model data with the smaller height cap. -/
def recap {u : Words} {D : Finset I} (M : ModelAt H u D)
    (hb : M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34007) : ModelAt 34007 u D :=
  { M with height_bound := hb }

theorem recap_overhead {u : Words} {D : Finset I} (M : ModelAt H u D)
    (hb : M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34007) :
    (recap M hb).overhead = M.overhead := rfl

/-- A mark over `M` is a mark over `recap M`: every field mentions only the model data. -/
def recapMark {u : Words} {D : Finset I} (M : ModelAt H u D)
    (hb : M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34007) {γ : K}
    {S : Polynomial K} (m : MarkAt (A := 179594) M γ S) :
    MarkAt (A := 179594) (recap M hb) γ S where
  bad := m.bad
  avoids_deleted := m.avoids_deleted
  scalar_fixed := m.scalar_fixed
  scalar_degree := by
    rw [recap_overhead]
    exact m.scalar_degree
  scalar_hits := m.scalar_hits
  pole_unit := m.pole_unit
  identity := m.identity

def recapFamily {u : Words} {D : Finset I} (M : ModelAt H u D)
    (hb : M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34007) {Γ : Finset K}
    (F : FamilyAt 179594 M Γ) : FamilyAt 179594 (recap M hb) Γ where
  scalar := F.scalar
  mark γ hγ := recapMark M hb (F.mark γ hγ)
  distinct := F.distinct

/-- In the middle window the height is at most `2863 + 463 = 3326`. -/
theorem height_of_mid {u : Words} {D : Finset I} (M : ModelAt H u D)
    (lo : 2400 ≤ M.overhead) (he : M.E.natDegree ≤ 2863) :
    M.E.natDegree + P0.amplitudeDegree M.A₀ M.A₁ ≤ 34007 := by
  have h := lo
  unfold P1.ModelAt.overhead at h
  omega

/-- `MidBound` from two height-34007 windows at agreement 179594, split after `t`. -/
theorem midBound_of_split {t : ℤ} {c₁ c₂ c : ℕ}
    (left : Window34007 2400 t c₁) (right : Window34007 (t + 1) 2863 c₂)
    (h₁ : c₁ ≤ c) (h₂ : c₂ ≤ c) : MidBound c := by
  intro u D M Γ F lo he
  have hb := height_of_mid M lo he
  have hhi : M.overhead ≤ 2863 := by
    have := Koala6984.Closing.overhead_le_degree M
    omega
  have lo' : 2400 ≤ (recap M hb).overhead := by rw [recap_overhead]; exact lo
  have hi' : (recap M hb).overhead ≤ 2863 := by rw [recap_overhead]; exact hhi
  by_cases hs : (recap M hb).overhead ≤ t
  · exact (left u D (recap M hb) Γ (recapFamily M hb F) lo' hs).trans h₁
  · exact (right u D (recap M hb) Γ (recapFamily M hb F) (by omega) hi').trans h₂

/-- One height-34007 window over the whole middle range. -/
theorem midBound_of_window {c₀ c : ℕ} (w : Window34007 2400 2863 c₀) (h : c₀ ≤ c) :
    MidBound c := by
  intro u D M Γ F lo he
  have hb := height_of_mid M lo he
  have hhi : M.overhead ≤ 2863 := by
    have := Koala6984.Closing.overhead_le_degree M
    omega
  have lo' : 2400 ≤ (recap M hb).overhead := by rw [recap_overhead]; exact lo
  have hi' : (recap M hb).overhead ≤ 2863 := by rw [recap_overhead]; exact hhi
  exact (w u D (recap M hb) Γ (recapFamily M hb F) lo' hi').trans h

end
end Koala6984.Middle
