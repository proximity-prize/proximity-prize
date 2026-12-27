import ProximityPrize.SubmissionLower.RevisedCatalog
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}
variable {E : ℚ} {D : Certificate.Interval.Terms E}

theorem first_new (F : R) : firstProjection.rate F =
    3/4*intrinsic F + planeB F*88024/(4*276800) := by
  rw [Projection.rate,seed_wt]
  change 3/4 * intrinsic F + (planeB F:ℚ)*88024 / (4*((276799:ℕ)+1:ℚ)) = _
  norm_num

theorem first_grows (F : R) : firstPane.rate F ≤ firstProjection.rate F := by
  rw [first_new,first_eq]
  apply add_le_add le_rfl
  rw [show (planeB F:ℚ) / (4*Dual.B) = (planeB F:ℚ) * (1/(4*Dual.B)) by ring,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num [Dual.B]) (Nat.cast_nonneg _)

def Admissible72 (v : Family) (P : Ideal R) : Prop :=
  match v with
  | .full => Classified .full P
  | .front => Classified .front P
  | .weak => ∃ F d, PlaneLaw P F d ∧ 1 ≤ planeY F ∧ 5 ≤ planeX F ∧ 1 ≤ planeB F
  | _ => True

def Gates72 (D : Certificate.Interval.Terms E) : Prop :=
  D.g.Y = weakTop ∧ D.h.Y = 3389035031273/1149396914400

theorem Admissible72.directions {v : Family} (f : Admissible72 v P) (b : Gates72 D) :
    (v.useG → baseProjection.Screen D.g P) ∧
    (v.useH → firstProjection.lens.Screen D.h P) := by
  have ha : D.h.Y ≤ halfTop := by rw [b.2];norm_num [halfTop]
  cases v with
  | full =>
    change Classified .full P at f
    rcases f with h|⟨F,d,q,h⟩
    · contradiction
    exact ⟨fun _ => ⟨F,d,q,b.1.le.trans (full_weak.trans h)⟩,
      fun _ => ⟨F,d,q,(ha.trans (top_half (l:=firstPane) h)).trans (first_grows F)⟩⟩
  | weak =>
    obtain ⟨F,d,q,hy,hx,hb⟩ := f
    have h : weakTop ≤ intrinsic F := by
      rw [q.intrinsic_eq,weakTop,Dual.V]
      have hu : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
      have hv : (5:ℚ) ≤ planeX F := by exact_mod_cast hx
      linarith only [hu,hv]
    refine ⟨fun _ => ⟨F,d,q,b.1.le.trans h⟩,fun _ => ⟨F,d,q,?_⟩⟩
    change D.h.Y ≤ firstProjection.rate F
    rw [first_new,b.2]
    have hp : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
    unfold weakTop at h
    linarith only [h,hp]
  | front =>
    change Classified .front P at f
    rcases f with h|⟨F,d,q,h⟩
    · contradiction
    exact ⟨by simp [Family.useG],fun _ => ⟨F,d,q,(ha.trans h).trans (first_grows F)⟩⟩
  | back => simp [Family.useH,Family.useG]
  | base => simp [Family.useH,Family.useG]
end Iris71.Geo

namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction

def Shape72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      ∃ v : Dual.Family, let y := WithGrade r v
        Admissible72 v P ∧ ParentCase (venue (band h m) i) y P ∧ CapsAt (venue (band h m) i) y

theorem shaped (s : Shape72) : Catalog72 := by
  intro g w t h m N rows i j b cut sel _ _ _ P hp _ hn ho
  obtain ⟨v,hv,c,l⟩ := s b cut sel P hp hn ho
  have good : Gates72 (pricing72 h m b.high).terms := (pricing72 h m b.high).gates
  have pass := hv.directions good
  exact ⟨v,pass.1,pass.2,c,l⟩

end Atlas71.Physical.Mixed.Numeric
end
end
