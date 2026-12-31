import ProximityPrize.SubmissionLower.QuadLoomFluxFare611
import ProximityPrize.SubmissionLower.QuadLoomFluxFare612
import ProximityPrize.SubmissionLower.QuadLoomFluxFare613
import ProximityPrize.SubmissionLower.QuadLoomFluxFare621
import ProximityPrize.SubmissionLower.QuadLoomFluxFare721
import ProximityPrize.SubmissionLower.QuadLoomFluxFare722
import ProximityPrize.SubmissionLower.QuadLoomFluxFare731
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Cramer.Flux
open MvPolynomial (degreeOf)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form k} {e w : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (Flux.R k)[X]} {F : Flux.R k}
open Cross
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Firm.flux_fare7 (h : Firm Γ g S T I site value A B)
    (hd : 7=max (degreeOf 1 A) (degreeOf 1 B+1)) (hB : (polar k B).natDegree=6)
    (hp : Plucker B W w)
    (t : Flux.Track A B (energy A W) w) (ho : Operates A B W)
    (hD : plate B≠0) (hE : energy A W≠0) :
    ∃ H D F, Parts I site value B w H D F ∧ IsRelPrime D (energy A W) ∧
      2≤D.natDegree ∧ D.natDegree≤3 ∧ Solid (liftPlane H) ∧ liftPlane H∣energy A W := by
  obtain ⟨H,D,F,z,hr,hn,hl,hu⟩ := h.flux_duty7 hd hB hp t ho hD hE
  refine ⟨H,D,F,z,hr,hl,hu,?_⟩
  have hk : (liftPlane H).natDegree+D.natDegree=6 := by
    rw [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
    exact hB
  rcases (show D.natDegree=2 ∨ D.natDegree=3 by omega) with hq|hq
  · obtain ⟨μ,r,m,hm,hn',hw,h₁,h₂⟩ := z.seamRiver h hp t (by decide : 4≤6) (by decide)
      hd hB hr (by omega) (by omega) ⟨249,243,10223,187,499,0⟩ ⟨92,68,10512,69,94,14⟩ (by decide) (by decide)
    rw [show (liftPlane H).natDegree=4 by omega,hq] at hw
    rcases hw with haz|⟨hf,haz⟩|⟨hs,haz⟩
    · exact ((haz 7 8).fare721 hm hn' h.size h₁ h₂).elim
    · exact (haz.fare722 hm hn' h.size h₁ h₂).elim
    exact ⟨hs,hs.divisor z.hp hn⟩
  · obtain ⟨μ,r,m,hm,hn',hw,h₁,h₂⟩ := z.seamRiver h hp t (by decide : 4≤6) (by decide)
      hd hB hr (by omega) (by omega) ⟨249,243,10223,187,499,0⟩ ⟨92,68,10512,69,94,14⟩ (by decide) (by decide)
    rw [show (liftPlane H).natDegree=3 by omega,hq] at hw
    rcases hw with haz|⟨hf,haz⟩|⟨hs,haz⟩
    · exact ((haz 2 5).fare731 hm hn' h.size h₁ h₂).elim
    · omega
    exact ⟨hs,hs.divisor z.hp hn⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def twice : Benefit := ⟨fun u s _ => u-2*s,0,1,0⟩
def Amplified {ι:Type} (z : Benefit) (I : Finset ι) (μ : ι → ℕ)
    (p q N h m : ℕ) :=
  ∃ (a:ι → Mark) (x y w:ℕ), Draft I μ p q N h m a x y w ∧
    (∑i∈I,z.gain (μ i) (a i).s (a i).v) ≤ z.n*N + z.h*h + z.x*x+w

abbrev Wage.soundW (b : Wage) (z : Benefit) (p q : ℕ) :=
  b.c*(p-1)*2 + b.f*z.x ≤ b.t ∧
  b.d*(2*q) ≤ b.t ∧ b.k*q + b.f ≤ b.d*q

variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {a : ι → Mark} {b : Wage} {g : Benefit}
    {p q N h m w x y : ℕ}

theorem Draft.amplified (z : Draft I μ p q N h m a x y w) (hb : b.soundW g p q)
    (h₀ : (∑i∈I,g.gain (μ i) (a i).s (a i).v) ≤ g.n*N+g.h*h+g.x*x+w) :
    (∑i∈I,b.extraD g (μ i) (a i)) ≤ b.top g p q N h m := by
  obtain ⟨hx,hy,hw⟩ := hb
  have hf' := Nat.mul_le_mul_left b.f h₀
  have hk' := Nat.mul_le_mul_left b.k z.turn
  have h₁ := Nat.mul_le_mul_right x hx
  have h₂ := Nat.mul_le_mul_right y hy
  have h₃ := Nat.mul_le_mul_right w hw
  have h₄ := Nat.mul_le_mul_left b.t z.space
  have h₅ := Nat.mul_le_mul_left b.c z.static
  have h₆ := Nat.mul_le_mul_left b.d z.dynamic
  simp only [Wage.extraD,Wage.top,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc] at h₁ h₂ h₃ h₄ h₅ h₆ hf' hk' ⊢
  omega



section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {p q h m f g c : ℕ}
    {u v : Frame} {b : Wage} {r : ℕ → ℕ}

theorem Amplified.dual {a : Benefit} (z : Amplified a I μ p q 132162 h m)
    (hu : ∀i∈I,μ i≤p+q+2)
    (h₁ : u.draw I μ (p+q+1) h m) (h₂ : v.draw I μ (p+q+1) h m)
    (hb : b.soundW a p q) (hc : InspectD b a p q r)
    (hf : ∀ i:ℕ, i ≤ p+q+2 →
      f*u.right (p+q+1) i + g*v.right (p+q+1) i ≤
      f*u.left (p+q+1) i + g*v.left (p+q+1) i + r i + c) :
    f*u.start (p+q+1) h m I.card + g*v.start (p+q+1) h m I.card ≤
    f*u.finish (p+q+1) h I.card + g*v.finish (p+q+1) h I.card +
      b.top a p q 132162 h m + I.card*c := by
  obtain ⟨A,x,y,w,ha,hb'⟩ := z
  have ht := ha.amplified hb hb'
  have h₃ := sum_le_sum (s:=I) fun i hi => (hf _ (hu i hi)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (hc.le (hu i hi) (ha.site i hi)) _) _)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h₃
  unfold Frame.draw at h₁ h₂
  have h₄ := Nat.mul_le_mul_left f h₁
  have h₅ := Nat.mul_le_mul_left g h₂
  simp only [mul_add] at h₄ h₅
  omega
end
end Aster71.Plane.Cramer.Flux
end
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
variable {ι : Type} {I : Finset ι} {μ : ι→ℕ} {h m : ℕ}
private def u : Frame := ⟨790,302,11804,550,1098,0⟩
private def v : Frame := ⟨98,53,12297,71,157,21⟩
private def b : Wage := ⟨777865454852681184,155495143536960704,133281551603109152,222135919338515232,22213548290393460⟩
private def r (i:ℕ) := [0, 0, 133281551603109152, 444271838677030560, 599766938570533172, 1221747512718375988, 1844117867677554560, 2466098441825397248].getD i 0

private theorem test : InspectD b twice 3 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    32919*u.right 6 i + 225615*v.right 6 i ≤
    32919*u.left 6 i + 225615*v.left 6 i + r i + 1576426109076721186160 := by
  interval_cases i <;> decide +kernel

theorem Amplified.amp624 (z : Amplified twice I μ 3 2 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,550,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundW twice 3 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,twice,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
