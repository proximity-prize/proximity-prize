-- SkyFourArms
import ProximityPrize.SubmissionLower.TwiceSlateord6_18
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {z : Quartet}

theorem four_link {z : Quartet} (hz : z.sound B) {p : Beam} {k : ℕ}
    (hb : 0 < b) (hs : linked p B z.front (z.part b (k+b*i)))
    {r e : ℕ} (hr : r ≤ k) (hj : j ≤ e) {m : ℚ}
    (hh : (z.front.d:ℚ)+z.front.v*((τ:ℚ)+i) ≤ m)
    (ha : z.read b (e+i) (k+b*i) ≤ m) :
    (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((B:ℚ)-i-(r:ℚ)/b) ≤ m := by
  let a₀ := z.part b (k+b*i)
  let x := ((k+b*i:ℕ):ℚ)/b
  have h₁ : a₀.pay (j+i) x ≤ m := by
    apply le_trans _ ha
    change a₀.pay (j+i) x ≤ a₀.pay (e+i) x
    unfold Piece.pay
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.add_le_add_right hj _)) (by positivity))) le_rfl
  have hc := combine hs hz.1 (show 0 ≤ x by unfold x;positivity) hh h₁
  have hi : x = (k:ℚ)/b+i := by
    unfold x
    push_cast
    field_simp
  rw [hi] at hc
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le (α:=ℚ) |>.mpr hr) (Nat.cast_nonneg b)) (Nat.cast_nonneg (α:=ℚ) p.g)
  have h₃ : (p.u:ℚ)+p.v=denRoof := by exact_mod_cast hs.2.1
  linarith only [hc,h₂,congrArg (fun w : ℚ => w*i) h₃]

def QuadArm (r : Ticket) (z : Quartet) (A B lo hi h : ℕ) (F : R) (Γ : Finset K) (a : Piece) : Prop :=
  ∃ u : Cue, Fits (u.tangent lo hi) (tray F A B) h ∧
    (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) ∧
    tray F A B = u.box r (planeA F) (planeB F) ∧ u.B = B ∧
    linked (u.beam r lo hi) B z.front a

theorem exclude_four (tp : TrimPrice) (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (hz : z.sound B)
    (one : QuadArm r z A B lo hi h F Γ z.front)
    (two : QuadArm r z A B lo hi h F Γ z.second) (three : QuadArm r z A B lo hi h F Γ z.third)
    (four : QuadArm r z A B lo hi h F Γ z.back)
    (n i : ℕ) :
    excludes (fun j e => mulAt h*z.read (planeB F) j e) F
      (layers g s t h (planeA F*A) (planeB F*B) n) (tray F A B) i n := by
  intro Q hQ hd Q₀ h₀ he
  let j := (vertical F Q).rootMultiplicity G
  let τ := (vertical F Q).natDegree
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : τ ≤ a 2 := by
    unfold τ
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hj : j ≤ a 2 := by
    have hu := p.root_le (G:=G) hne
    rw [he,degreeOf_eq_sup,ea] at hu
    exact hu
  let S := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he',ee⟩ := exists_mem_eq_sup _ (show S.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨hmem,hj'⟩ := mem_filter.mp he'
  let b := planeB F
  have hgate : QuadArm r z A B lo hi h F Γ (z.part b (e 4+b*i)) := by
    unfold Quartet.part
    split
    · split
      · exact one
      · exact two
    · split
      · exact three
      · exact four
  obtain ⟨u,fit,hbig,eq,hB,link⟩ := hgate
  obtain ⟨e₀,he₀,hj₀,hr⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  have hr' : e₀ 4 ≤ e 4 :=
    (le_sup (s:=S) (f:=fun y : Vector5 => y 4) (mem_filter.mpr ⟨he₀,hj₀⟩)).trans_eq ee
  have hai : a 2+i ≤ 28892 := by
    have h := (mem_bin.mp h₀ a ha).2.1
    rw [eq] at h
    simp only [Cue.box] at h
    have : i ≤ r.y*i := Nat.le_mul_of_pos_left i hy
    omega
  let m := max (z.read b (a 2+i) (a 4+b*i)) (z.read b (e 2+i) (e 4+b*i))
  have hf : (z.front.d:ℚ)+z.front.v*((τ:ℚ)+i) ≤ m := by
    have ha₀ := z.floor hz fit.b (e:=a 4+b*i) hai
    rw [Nat.cast_add] at ha₀
    refine le_trans ?_ (ha₀.trans (le_max_left ..))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (by exact_mod_cast hd') le_rfl) (by positivity))
  have ht' := four_link hz fit.b link hr' hj' hf (show z.read b (e 2+i) (e 4+b*i) ≤ m from le_max_right ..)
  have hprice : (n+1:ℚ) ≤ mulAt h*m := by
    refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht' (mul_pos h)))
    have hok : (u.beam r lo hi).check u.B = true := by rw [hB];exact link.1
    rw [eq,←hB,← Cue.short hy hx hok (planeA F)]
    unfold mulAt
    field_simp [denRoof_pos.ne']
    rfl
  rcases le_total (z.read b (a 2+i) (a 4+b*i)) (z.read b (e 2+i) (e 4+b*i)) with hp|hp
  · unfold m at hprice
    rw [max_eq_right hp] at hprice
    exact ⟨e,hmem,hprice⟩
  unfold m at hprice
  rw [max_eq_left hp] at hprice
  exact ⟨a,ha,hprice⟩
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

def Quartet.pitch (z : Quartet) (B : ℕ) : Pitch :=
  let v := (z.speed B+B-1)/B
  ⟨(z.center B+2*B-1)/(2*B),denRoof-(v+pad),v,1,0,1⟩

def Quartet.paidFor (z : Quartet) (B : ℕ) :=
  let p := z.pitch B
  z.sound B ∧ z.center B ≤ 2*B*p.c ∧ z.speed B ≤ B*p.v ∧ p.v+pad ≤ denRoof

theorem quad_under {V : ℕ → System} {z : Quartet} {r : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F) (hB : 0 < B)
    (ok : z.paidFor B) (hg : (z.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b ((z.pitch B).units (tray F A B) r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes (fun j e => mulAt h*z.read (planeB F) j e)
      F (V n) (tray F A B) i n) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨hz,hc',hs',hp'⟩ := ok
  have hf := z.cost (q:=tray F A B) pb hB hz hc' hs'
  have hmin : 1 ≤ mulAt h*pad := by
    have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
    norm_num [mulAt,pad,denRoof,scale12]
    linarith
  have h₂ : mulAt h*(z.pitch B).v+1 ≤ mulAt h*((denRoof:ℚ)-(z.pitch B).u) := by
    change _ ≤ mulAt h*((denRoof:ℚ)-(↑(denRoof-((z.pitch B).v+pad):ℕ):ℚ))
    rw [Nat.cast_sub hp',Nat.cast_add]
    linarith only [hmin]
  have ht' := bound l pa pb (mul_pos h) hu ho (scaled hf (mul_pos h)) h₂ hg t
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*((z.pitch B).units (tray F A B) r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']
end Mosaic
end Iris71.Geo.Radial
end
end Twice
