-- SkyFourCost
import ProximityPrize.SubmissionLower.TwiceSlateord5_18
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {v v₂ v₃ : Cue} {z : Quartet}

def combineFour (p a c d : Beam) (B K L M : ℕ) : Quartet :=
  let x := connect p a B K
  ⟨K,L,M,x.front,x.back,(connect p c B L).back,(connect p d B M).back⟩

instance (z : Quartet) (B : ℕ) : Decidable (z.paidFor B) := by
  unfold Quartet.paidFor
  dsimp only
  infer_instance

def otherArm (u v : Cue) (r : Ticket) (lo hi : ℕ) (z : Quartet) (a : Piece) :=
  v.pre r lo hi = true ∧ v.A = u.A ∧ v.B = u.B ∧ v.μ = u.μ ∧
    linked (v.beam r lo hi) u.B z.front a

instance (u v : Cue) (r : Ticket) (lo hi : ℕ) (z : Quartet) (a : Piece) :
    Decidable (otherArm u v r lo hi z a) := by unfold otherArm;infer_instance

def agreeFour (u x y v : Cue) (r : Ticket) (lo hi : ℕ) (z : Quartet) :=
  v.A = u.A ∧ v.B = u.B ∧ v.μ = u.μ ∧ z.paidFor u.B ∧
  linked (u.beam r lo hi) u.B z.front z.front ∧
  otherArm u x r lo hi z z.second ∧ otherArm u y r lo hi z z.third ∧
  linked (v.beam r lo hi) u.B z.front z.back

instance (u x y v : Cue) (r : Ticket) (lo hi : ℕ) (z : Quartet) :
    Decidable (agreeFour u x y v r lo hi z) := by unfold agreeFour; infer_instance

def passFour (u x y v : Cue) (r : Ticket) (lo hi : ℕ) (z : Quartet) :=
  let q := u.box r r.al r.bl
  let d := z.pitch u.B
  u.pre r lo hi && v.pre r lo hi && decide (agreeFour u x y v r lo hi z) && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)

def testFour (u x y v : Cue) (r : Ticket) (lo hi K L M : ℕ) :=
  passFour u x y v r lo hi (combineFour (u.beam r lo hi) (x.beam r lo hi)
    (y.beam r lo hi) (v.beam r lo hi) u.B K L M)

theorem regular_four (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Packet g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : passFour u v₂ v₃ v r lo hi z = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [passFour,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,pre⟩,hok⟩,hgood⟩,hcost⟩ := ok
  obtain ⟨ha₀,hb₀,hμ,pd,one,arm₂,arm₃,two⟩ := of_decide_eq_true hok
  obtain ⟨_,_,_,_,_,_,_,_,coh₂⟩ := coherent pre
  obtain ⟨fit₂,_⟩ := coh₂ _ _ _ hc hl hh
  let q := tray F u.A u.B
  let d := z.pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy]
  have eq' : q = v.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy,ha₀,hb₀]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have fit' : Fits (u.tangent lo hi) q h := by rw [eq];exact fit
  have fit₂' : Fits (v.tangent lo hi) q h := by rw [eq'];exact fit₂
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have hbig₂ : (v.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) := by
    simp only [Cue.tangent,hμ]
    exact hbig
  have aux {other : Cue} {a : Piece} (had : otherArm u other r lo hi z a) :
      QuadArm r z u.A u.B lo hi h F Γ a := by
    obtain ⟨hother,ea,eb,em,hln⟩ := had
    obtain ⟨_,_,_,_,_,_,_,_,ho⟩ := coherent hother
    obtain ⟨fo,_⟩ := ho _ _ _ hc hl hh
    have ex : q = other.box r (planeA F) (planeB F) := by
      simp only [q,Cue.box,tray,hx,hy,ea,eb]
    have fx : Fits (other.tangent lo hi) q h := by rw [ex];exact fo
    have gx : (other.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) := by
      simp only [Cue.tangent,em]
      exact hbig
    exact ⟨other,fx,gx,ex,eb,hln⟩
  have h1 : QuadArm r z u.A u.B lo hi h F Γ z.front := ⟨u,fit',hbig,eq,rfl,one⟩
  have h2 : QuadArm r z u.A u.B lo hi h F Γ z.back := ⟨v,fit₂',hbig₂,eq',hb₀,two⟩
  have he := quad_under (V:=layers g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hB pd hg hv (fun _ => fit'.layers_le)
    (fun n i _ => exclude_four tp pk hl' hh' ht l gr p hs hy₀ hxy pd.1 h1 (aux arm₂) (aux arm₃) h2 n i)
    (horizon h)
  exact he.not_ge hw
theorem valid_four (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : passFour u v₂ v₃ v r lo hi z = true) : r.Valid lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [passFour,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular_four tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
end Mosaic
end Iris71.Geo.Radial
end
end Twice
