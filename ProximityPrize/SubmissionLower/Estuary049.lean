-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary048

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DaleFrontier71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Chord
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem pole_dale71 (h : Chord r g t B V F a w)
    (hl : 186150000000000001 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) :
    B.natDegree ≤ 5222 := by
  have hb := h.pin_sum71 (by omega) hm
  obtain ⟨_,_,u,M,U,H,_⟩ := Dual71.both h hb hm
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,Polynomial.natDegree_normalize]
  have hi := h.pole_slack71 (by omega) hm
  by_contra! hwide
  have hc := Research7000.FarDaleTerminalCount.count M U (by omega) (by omega)
  omega
end Koala73.Slices.Orbit.Chord
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (σ)
open scoped Classical
namespace Chord
open Polynomial
variable {g F : Decoders} {t : Finset K} {a j : ℕ}
variable {w y c z : K} {B V A D P Q : Polynomial K} {r : I → K}
variable (h : Chord r g t B V F a w)
variable {G L Y₀ : Polynomial K}
end Chord
end Koala73.Slices.Orbit
namespace Koala71.Slices
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Chord
open scoped Classical
end Koala71.Slices
end
end
end

/- DobbyTightNative71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
noncomputable section
namespace Koala73.Slices.Orbit
open Polynomial Finset Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K}
variable {B V : Polynomial K} {a j : ℕ} {w : K}
namespace DobbyTight71
open Lower6960.FarDobbyTightRescueGeometry (Model)
theorem native_count (hchart : Dual71.Chart B.natDegree w g t)
    (hin : Set.InjOn g (↑t : Set K))
    (hdeg : ∀ z ∈ t, (g z).natDegree ≤ 125861 + 2*B.natDegree)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hlo : 1 ≤ B.natDegree) (hhi : B.natDegree ≤ 5222) :
    t.card ≤ 186100000000000000 := by
  let M : Model 0 ∅ := ⟨B,w,r⟩
  have he (z : K) (hz : z ∈ t) : ((g z).natDegree : ℤ) ≤ 125861 + 2*M.overhead := by
    change ((g z).natDegree : ℤ) ≤ 125861 + 2*(B.natDegree : ℤ)
    exact_mod_cast hdeg z hz
  let f : Lower6960.FarDobbyTightRescueGeometry.Family M t := ⟨g, fun z hz =>
    ⟨⟨marks r (g z),hm z hz⟩, Or.inr (he z hz), fun _ hx => (mem_filter.mp hx).2⟩, hin⟩
  obtain ⟨D,⟨Crt⟩,hr,hp⟩ := hchart
  exact Research7000.FarDobbyTightTerminalCount.count M f Crt hr hp hlo hhi
end DobbyTight71
namespace Chord
theorem dobby_tight71 (h : Chord r g t B V F a w) (ht : 186150617816332670 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : a + B.natDegree ≤ 5209 := by
  by_contra! ha
  have hb := h.pole_dale71 (by omega) hm
  have hd := Moss71.floor h.toPacket (by omega) hm
  have hc := DobbyTight71.native_count (B:=B) (Dual71.charts h le_rfl) h.inj
    (fun z hz => le_trans (h.degree z hz) (by omega)) hm (by omega) hb
  omega
end Chord
end Koala73.Slices.Orbit
end
end

/- SlimWindow71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable (J : Jet R)
inductive Narrow (l r e H : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) (hz : d ≤ H) : Narrow l r e H (J.raw h a b c d)
  | zero : Narrow l r e H 0
  | add {x y : R} : Narrow l r e H x → Narrow l r e H y → Narrow l r e H (x+y)
  | sub {x y : R} : Narrow l r e H x → Narrow l r e H y → Narrow l r e H (x-y)
variable {J} {l r e l' r' e' H H' : ℕ} {x y : R}
theorem Narrow.mul (hx : J.Narrow l r e H x) (hy : J.Narrow l' r' e' H' y) :
    J.Narrow (l+l') (r+r') (e+e') (H+H') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ h₈ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem Narrow.expand (hx : J.Narrow l r e H x) (hr : r ≤ r') (he : e' ≤ e) (hh : H ≤ H') :
    J.Narrow l r' e' H' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h)) (h₇.trans hh)
def Ticket (J : Jet R) (a b c s k H : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.Narrow (b+2*c) (b+2*c+s) (c+1) H (x-J.raw 0 a b c 0)
theorem Ticket.mul {p q v w f : ℕ} (hu : J.Ticket a b c s k H) (hv : J.Ticket p q v w f H') :
    J.Ticket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.Narrow (b+2*c) (b+2*c+s) c H (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have hq : J.Narrow (q+2*v) (q+2*v+w) v H' y := by
    have ht : J.Narrow (q+2*v) (q+2*v+w) v H' (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
  exact h₃
theorem Ticket.spare (hu : J.Ticket a b c s k H) (hs : s ≤ i) (hh : H ≤ H') : J.Ticket a b c i k H' := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl hh⟩
end Jet
end Koala73.Pivot71
end
end

/- SlimSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot71
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.slim_one (hp : J.Hit) : J.Ticket 1 0 0 1 1 0 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_two (hp : J.Hit) : J.Ticket 1 0 0 2 2 0 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_three (hp : J.Hit) : J.Ticket 1 0 0 3 3 1 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_cross (hp : J.Hit) : J.Ticket 1 1 0 1 2 0 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_tall (hp : J.Hit) : J.Ticket 1 1 0 2 3 1 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_high (hp : J.Hit) : J.Ticket 1 0 1 2 3 1 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.slim_cubic (hp : J.Hit) : J.Ticket 1 2 0 1 3 1 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide))
end Jet
end Koala73.Pivot71
end
end
