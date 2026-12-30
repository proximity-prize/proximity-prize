import ProximityPrize.SubmissionLower.PeakBump7116
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.PeakWindow7114
import ProximityPrize.SubmissionLower.Frost093
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def sale (i : Bin) : Scheme :=
  if i.lo = 0 then lots0 else
  if i.lo = 1250 then lots1 else
  if i.lo = 2602 then lots2 else
  if i.lo = 4072 then lots3 else
  if i.lo = 4832 then lots4 else
  if i.lo = 5067 then lots5 else
  if i.lo = 5190 then lots6 else
  if i.lo = 5294 then lots7 else
  if i.lo = 5408 then lots8 else
  if i.lo = 5504 then lots9 else
  if i.lo = 5544 then lots10 else
  if i.lo = 5591 then lots11 else
  if i.lo = 5640 then lots12 else
  if i.lo = 5693 then lots13 else
  if i.lo = 5738 then lots14 else
  if i.lo = 5788 then lots15 else
  if i.lo = 5830 then lots16 else
  if i.lo = 5878 then lots17 else
  if i.lo = 5936 then lots18 else
  if i.lo = 5997 then lots19 else
  if i.lo = 6066 then lots20 else
  if i.lo = 6137 then lots21 else
  if i.lo = 6216 then lots22 else
  if i.lo = 6270 then lots23 else
  if i.lo = 6297 then lots24 else
  if i.lo = 6313 then lots25 else
  if i.lo = 6323 then lots26 else
  if i.lo = 6331 then lots27 else
  if i.lo = 6351 then lots28 else
  if i.lo = 6369 then lots29 else
  if i.lo = 6375 then lots30 else
  if i.lo = 6379 then lots31 else
  if i.lo = 6394 then lots32 else
  if i.lo = 6404 then lots33 else
  if i.lo = 6409 then lots34 else
  if i.lo = 6415 then lots35 else
  if i.lo = 6424 then lots36 else
  if i.lo = 6463 then lots37 else
  if i.lo = 6554 then lots38 else
  if i.lo = 6658 then lots39 else
  if i.lo = 6769 then lots40 else
  if i.lo = 6883 then lots41 else
  if i.lo = 6999 then lots42 else
  if i.lo = 7115 then lots43 else
  if i.lo = 7240 then lots44 else
  if i.lo = 7293 then lots45 else
  if i.lo = 7351 then lots46 else
  if i.lo = 7411 then lots47 else
  if i.lo = 7443 then lots48 else
  if i.lo = 7478 then lots49 else
  if i.lo = 7507 then lots50 else
  if i.lo = 7519 then lots51 else
  if i.lo = 7529 then lots52 else
  if i.lo = 7537 then updated53 else
  if i.lo = 7549 then lots54 else
  if i.lo = 7645 then lots55 else
  lots56
theorem auctionOk : (bp0::peakLane).all
    (fun i => legal (sale i) i.hi (Settlement.peakCost i)) = true := by decide +kernel

theorem below {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {i j : Bin}
    (hi : i ∈ bp0::peakLane)
    (hf : (Settlement.mkFrame 11431922 15480 i j).safe (Settlement.peakCost i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
      (∑ a ∈ I, (r a).N)+(Settlement.mkFrame 11431922 15480 i j).bill) :
    card < 264940000000000000 := by
  have bound := settle (List.all_eq_true.mp auctionOk i hi) hgrid hrow hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at bound
  unfold Settlement.scale at he
  push_cast
  linarith only [he,bound,hb]
end Iris71.Certificate.Corridor.Auction.Peak
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {h : ℕ} {J : Ideal R}
structure Interval (z τ μ E : ℚ) : Prop where
  live : 0 ≤ τ
  order : τ < z
  limit : ∃ m, z < m ∧ m < μ ∧
    house*E^2*(1673/10000) ≤ 40000000 * (m-z+1673/10000*(z-τ)) * (z-τ)

theorem Quick.small (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows)
    (sd : Interval z τ (value M) E) : area5 P 3 ≤ 40000000 := by
  obtain ⟨hs,hg,m,hz,hu,hc⟩ := sd
  have hh := speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
    (by simpa using hf) (by simp)
  simp only [sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
  have hp := house_pos
  have he := ss.scale.large
  have ht := sub_pos.mpr hg
  have hm := sub_pos.mpr hz
  have hv : 0 < (m-z+1673/10000*(z-τ)) * (z-τ) := by positivity
  apply le_of_mul_le_mul_left _ hv
  have h₀ : house * E ^ (5-3-divLevel P) ≤ house * E^2 := by
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    unfold divLevel
    split
    · simp only [show 5-3-1=1 from rfl,pow_one]
      have hh := ss.scale.ratio
      have h₁ : 1 ≤ E := by
        have hw : C ≤ G := by
          have h₀ := ss.weights.high 3
          rw [ss.weights.first] at h₀
          exact h₀
        have h₀ : (C:ℚ) ≤ G := by exact_mod_cast hw
        rw [hh] at h₀
        have hpos : (0:ℚ) < C := by exact_mod_cast ss.scale.pos
        nlinarith only [hpos,h₀]
      nlinarith
    exact le_rfl
  have hpos : 0 < house * E ^ (5-3-divLevel P) := by positivity
  rw [show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
    area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
  have h₁ := (div_le_iff₀ hpos).mp hh
  linarith only [h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 1673/10000)]
theorem Quick.axis_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 3) : TwoLight P := by
  by_contra hn
  have h := jet_cost hf.prime hn (hf.dimP.trans hd.symm)
  rw [jetMass_top hf.prime hd,hf.dimP] at h
  have he := h.trans (hf.small ss sd)
  norm_num [p7000,Dual.V] at he
theorem Quick.linked_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 2) : OneLight P := by
  by_contra hn
  have h := double_seed_price hf.prime hf.dimP hd hn
  have he := (mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
    (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ Settlement.B by norm_num [Settlement.B])) (Nat.cast_nonneg _))).trans
    (h.trans (hf.small ss sd))
  norm_num [hd,p7000,Settlement.B] at he
theorem Quick.is_parent (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : seedIdeal P = ⊥) (hv : Nonconstant P 0) (hd : dim (jetIdeal P) ≠ 1) :
    ∃ axis, Parent P axis := by
  have hh := jet_dimension hf.prime
  have he := hf.dimP
  have : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
  rcases this with h | h
  · exact ⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
  exact ⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have h₀ : area5 P 3 ≤ 42468807 := by
    exact (hf.small ss sd).trans (by norm_num)
  have h := graph_minimum (d:=2) hf.prime hf.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h (show 0 ≤ Settlement.B by norm_num [Settlement.B])).trans
    ((edge_t hf.dimP).trans h₀)
  norm_num [p7000,Settlement.B] at hh
theorem Quick.dependent_count (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hi : seedIdeal P ≠ ⊥) (hs : Nonconstant P 3) (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 371882391 * area5 P 3 := by
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using mul_nonneg (show (0:ℚ) ≤ 371882391 by norm_num)
      ((show (0:ℚ) ≤ (14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
  have he := hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := surface_charge hf.prime hf.dimP hi he hz
  have hl := (edge_three hf.prime hf.dimP hs).1
  have ht := edge_t (d:=2) hf.dimP
  norm_num [p7000,Settlement.A,Settlement.B] at hh hl ht
  linarith only [hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem mass_two_extra (hp : P.IsPrime) (hd : dim P = 3) (ht : dim (jetIdeal P) = 1) :
    jetMass P ≤ degreeG P := by
  have hm := jet_steps hp 3
  rw [first_base] at hm
  have hb : dim (base (n:=4) P) = 2 := by have := base_step (n:=4) hp;omega
  have he : base (n:=3) (base (n:=4) P) = jetIdeal P := by rw [←first_base,extra_base]
  have hp' : (base (n:=4) P).IsPrime := hp.comap _
  have h₁ := cylinder_bound (n:=3) hp' (by rw [he,hb,ht])
    (l:=[jetBox]) (by simpa [ProperList] using jet_box_good) (by rw [he,ht];rfl)
  rw [he,List.map_cons,List.map_nil] at h₁
  have hl : ProperList [ray Ω 3,carry (incl Ω 3) jetBox] := by
    apply ProperList.cons
    · simpa [ProperList] using carry_good (incl Ω 3) jet_box_good
    exact varied_good _
  have h₂ := cylinder_bound (n:=4) hp (by rw [hd,hb]) hl (by rw [hb];rfl)
  have hs := carry_ray 3
  rw [projectVar_s,segment,←S_varied] at hs
  have hy := carry_jet 3
  rw [projectVar_s] at hy
  rw [List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4 = T from T_varied.symm] at h₂
  have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
    mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
      (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
        ((List.Perm.swap S T []).cons «Y»)))
  rw [jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
  exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Quick.jet_min (hf : Quick N C z τ P) (ht : dim (jetIdeal P) = 1) (hs : Nonconstant P 3) :
    600 * jetMass P ≤ area5 P 3 := by
  have h := mass_two_extra hf.prime hf.dimP ht
  obtain ⟨h₁,h₂⟩ := edge_three hf.prime hf.dimP hs
  norm_num [Settlement.A,Settlement.B] at h₁ h₂
  linarith only [h₁,h₂,h,jetMass_nn P]
theorem two_one (hv : TwoLight P) : OneLight P := by
  by_contra hn
  obtain ⟨F,hF,H,_,hh⟩ := hv
  obtain ⟨h₀,h₁⟩ := one_free hn hF
  exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))

theorem fixed_at_zero (hz : On g w₀ P Γ) (hu : ¬ Nonconstant P 0)
    (p : Ruling.Tuned.Agreement g w₀ Δ h) (hΓ : Γ ⊆ Δ) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z) (hx : z ∈ Γ) : point g w₀ z 0 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ ∃ axis, Parent P axis) : (Γ.card:ℚ) ≤ extra3 P := by
  have h₀ := area5_floor hf.prime hf.dimP
  have h₁ : 0 ≤ area5 P 3 := by linarith only [h₀]
  have h₂ : 6700000 * area5 P 3 ≤ extra3 P := by
    unfold extra3
    split <;> linarith only [h₁]
  have h₃ : 1 ≤ extra3 P := by linarith only [h₀,h₂]
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₃
  by_cases ha : Nonconstant P 3
  case neg => exact (single_s hz ha).trans h₃
  by_cases hj : dim (jetIdeal P) = 1
  · have h₄ := hf.jet_min hj ha
    have h₅ := hf.small ss sd
    have h₆ := jet_count pk ht.high hs hf.prime hj hz (by linarith only [h₄,h₅])
    linarith only [h₄,h₆,h₁,h₂]
  have hn : seedIdeal P ≠ ⊥ := fun he => hb (hf.is_parent ss sd he hv hj)
  have h₄ := hf.dependent_count ss sd hn ha hz
  have ho : OneLight P := by
    have hl := jet_dimension hf.prime
    have hd := hf.dimP
    have he : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
    exact he.elim (hf.linked_light ss sd) (fun h => two_one (hf.axis_light ss sd h))
  rw [extra3,if_pos ho]
  linarith only [h₁,h₄]
end Iris71.Certificate.Corridor.Section
end
end
end

section
section
set_option autoImplicit false
/- AtlasTraceFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
variable {m₀ : Fin 4 →₀ ℕ}
theorem cast_mem (f : Ring4) (d w a : ℕ) :
    incl Ω 4 f ∈ boxSpace slots Ω d w (seedCap a) ↔
    f ∈ boxSpace fourSlots Ω d w (fun _ => a) := by
  rw [incl,boxSpace,boxSpace,MvPolynomial.mem_restrictSupport_iff,MvPolynomial.mem_restrictSupport_iff,
    MvPolynomial.support_rename_of_injective (Fin.castSucc_injective _)]
  have hh (m : Fin 4 →₀ ℕ) : Finsupp.mapDomain Fin.castSucc m ∈ box slots d w (seedCap a) ↔
      m ∈ box fourSlots d w (fun _ => a) := by
    let r := Finsupp.mapDomain Fin.castSucc m
    have h₀ : r 0 = m 0 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 0
    have h₁ : r 1 = m 1 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 1
    have h₂ : r 2 = m 2 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 2
    have h₃ : r 3 = m 3 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 3
    have h₄ : r 4 = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i,h⟩;fin_cases i <;> contradiction)
    change (r 0+r 1+r 2 ≤ d ∧ r 1+2*r 2 ≤ w ∧ _) ↔
      (m 0+m 1+m 2 ≤ d ∧ m 1+2*m 2 ≤ w ∧ _)
    rw [h₀,h₁,h₂]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro hs i
      fin_cases i
      exact h₃.ge.trans (hs 0)
    intro hs i
    fin_cases i
    · exact h₃.le.trans (hs 0)
    exact h₄.le
  constructor
  · exact fun h m hm => (hh m).mp (h (mem_image.mpr ⟨m,hm,rfl⟩))
  intro h m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact (hh t).mpr (h ht)
theorem lift_cast (hf : F ∈ tile slots d w₁ (seedCap a₁) n) :
    ∃ f, f ∈ tile fourSlots d w₁ (fun _ => a₁) n ∧ incl Ω 4 f = F := by
  have he : (fun i => n * seedCap a₁ i) = seedCap (n*a₁) := by
    funext i;fin_cases i <;> simp [seedCap]
  rw [tile,he] at hf
  have hx := ((box_mem slots).mp hf).2.2 1
  rw [seed_wt] at hx
  have h₀ : degreeOf 4 F = 0 := Nat.eq_zero_of_le_zero hx
  have hh : ∃ f : Ring4, incl Ω 4 f = F := by
    apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
    intro i hi
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi h₀).elim
  obtain ⟨f,rfl⟩ := hh
  exact ⟨f,(cast_mem f _ _ _).mp hf,rfl⟩
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceCounts71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
theorem trace_area (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne i₀ P) = 2) (hs : i₀ = 3 ∨ i₀ = 4) :
    jetMass P ≤ edgeCost (segment i₀) P 1 := by
  have hu : Good (segment i₀) := varied_good _
  have hh := seed_deg hp (by rw [hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
  rw [ht,List.replicate_one,Nat.cast_one,one_mul] at hh
  have hv : Good stageBox := padded_good ..
  have hx := mixed_mono (I:=P) (l:=[segment i₀]) (by simpa [ProperList] using hu)
    hd.le jet_good hv jet_wide
  rw [mixed_perm (repeat_pair jet_good hu) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair hv hu) hd.le (List.Perm.swap ..)] at hx
  rw [jetMass,ht,edgeCost,List.replicate_one]
  exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem trace_reverse (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) ≠ 2) :
    dim (base (n:=4) P) = 1 ∧ 14448/88024 ≤ edgeCost T P 1 := by
  have hm := jet_steps hp 3
  obtain h|h := select_seed hp (by omega)
  · omega
  have he := trace_area hp hd ht (i₀:=4) (by omega) (.inr rfl)
  rw [segment,←T_varied] at he
  have hx := jetMass_floor hp
  rw [ht,pow_one] at hx
  rw [←first_base]
  exact ⟨by omega,hx.trans he⟩
theorem larger_room {d m a₁ n r : ℕ} (hd : 2*m+2 ≤ d)
    (h₀ : n*d ≤ 88024) (h₁ : n*(2*m+2) ≤ 28896) (h₂ : n*a₁ ≤ 3120000+r) :
    carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _ => a₁))^n) ≤ stageBox * S^r := by
  rw [full_face,mul_right_comm _ (T^276800),mul_assoc «Y»,←pow_add,←seedBox]
  rw [show 2*m+2 = 2*(m+1) by omega,box_power_eq fourSlots (by omega : 2*(m+1) ≤ d)]
  rintro _ ⟨f,hf,rfl⟩
  have hh := (cast_mem f _ _ _).mpr (show f ∈ boxSpace fourSlots Ω (n*d) (n*(2*(m+1)))
    (fun _ => n*a₁) from hf)
  apply box_incl slots _ _ _ hh
  · exact h₀
  · rw [show 2*(m+1) = 2*m+2 by omega];exact h₁
  intro i
  fin_cases i
  · exact h₂
  exact Nat.zero_le _

theorem broad_bound (hp : P.IsPrime) (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1)
    {U : Submodule Ω Ring4} (hu' : Good U) {u r : ℕ} (hr : carry (incl Ω 4) (U^u) ≤ stageBox * S^r)
    (hn : 0 < u) {q : ℚ} (hy : 88024 * edgeCost T P 1 +
      (r:ℚ) * (88024/276800) * edgeCost S P 1 ≤ (u:ℚ) * q) :
    mixed (base P) [U] ≤ q := by
  have hl : ProperList [U^u] := by
    simpa [ProperList] using hu'.pow u
  have hh := cylinder_bound (n:=4) hp (by rw [hb,hd]) hl (by simp [hb])
  rw [List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp [ProperList]) hb.le hu',
    show ray Ω 4 = T from T_varied.symm] at hh
  have hv := carry_good (incl Ω 4) (hu'.pow u)
  have hu : Good stageBox := padded_good ..
  have step (r : ℕ) (h : carry (incl Ω 4) (U^u) ≤ stageBox*S^r) :
      mixed P [T,carry (incl Ω 4) (U^u)] ≤ mixed P [T,stageBox] + r * mixed P [S,T] := by
    have h₁ := mixed_mono (I:=P) (l:=[T]) (by simpa [ProperList] using T_good)
      hd.le hv (hu.mul (S_good.pow r)) h
    rw [mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
        mixed_plus (J:=P) (L:=[T]) (by simpa [ProperList] using T_good) hd.le hu S_good r,
        mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
    exact h₁
  have h₁ := step r hr
  have h₂ := mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3120000)) S_good) hd.le
  have h₃ : 276800 * mixed P [S,T] ≤ mixed P [S,stageBox] := by
    rw [mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
      mixed_plus (J:=P) (L:=[S]) (by simpa [ProperList] using S_good) hd.le
        (jet_good.mul (S_good.pow 3120000)) T_good 276800]
    push_cast
    linarith only [h₂]
  simp only [edgeCost,List.replicate_one] at hy
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by exact_mod_cast hn)
  linarith only [hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]

theorem broad_local (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5505) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) (hz : On g w₀ P Γ)
    (u m d a₁ r : ℕ) (q : ℚ) (hd' : 2*m+2 ≤ d) (hc : d < p7000)
    (h₀ : u*d ≤ 88024) (h₁ : u*(2*m+2) ≤ 28896) (h₂ : u*a₁ ≤ 3120000+r)
    (ha : 0 < a₁) (hn : 0 < u) (hi : a₁ < Γ.card)
    (hy : 88024 * edgeCost T P 1 + (r:ℚ)*(88024/276800)*edgeCost S P 1 ≤ (u:ℚ)*q)
    (hx : 0 ≤ q) (hm : q+1 < grantSize d m a₁) :
    (Γ.card:ℚ) ≤ 263353*q := by
  have bound := broad_bound hp hd hb (box_good ..) (larger_room hd' h₀ h₁ h₂) hn hy
  suffices Nonempty (Trace g w₀ Γ 1 d (2*m+2) a₁ q) by
    exact Trace.payment this.some pk hh hs hd' hc hx hm hi
  refine ⟨fourSlots,(fun _ => a₁),fun i => ha,base (n:=4) P,hp.comap _,hb,
    fun z => point g w₀ z ∘ Fin.castSucc,?_,?_,bound,?_⟩
  · intro z _ y _ he
    exact seed_injective g w₀ (congrFun he 3)
  · intro z h f hf
    rw [MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
    exact hz z h _ hf
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := lift_cast hF
  exact ⟨f,hf,fun z => (MvPolynomial.eval_rename ..).symm⟩
set_option maxHeartbeats 10000000 in
theorem broad_fee (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5505) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (ht : dim (jetIdeal P) = 1) (hi : dim (removeOne 3 P) ≠ 2)
    (hz : On g w₀ P Γ) (hc : edgeCost T P 1 ≤ 35650000) :
    (Γ.card:ℚ) ≤ 14860000000 * edgeCost S P 1 + 29300000 * edgeCost T P 1 := by
  have h₂ := edge_nn (d:=1) S_good hd
  obtain ⟨hb,h₀⟩ := trace_reverse hp hd ht hi
  by_cases hΓ : 200000 < Γ.card
  case neg =>
    have h₃ : (Γ.card:ℚ) ≤ 200000 := by exact_mod_cast (not_lt.mp hΓ)
    linarith only [h₃,h₀,h₂]
  have step (u m d a₁ r : ℕ) (q : ℚ) := broad_local pk hh hs hp hd hb hz u m d a₁ r q
  by_cases hR : 4343995*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 247 57 356 12631 0 (356372470/1000000*edgeCost T P 1+0/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 4343995*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1958775*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 481 29 183 68746 29946826 (183002080/1000000*edgeCost T P 1+19798885179/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1958775*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1390804*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 602 23 146 103572 59230344 (146219270/1000000*edgeCost T P 1+31288358412/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1390804*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1149548*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 656 21 134 119481 75259536 (134182927/1000000*edgeCost T P 1+36483182126/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1149548*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 995369*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 687 20 128 128681 85283847 (128128094/1000000*edgeCost T P 1+39477083430/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 995369*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 855389*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 721 19 122 141957 99230997 (122085992/1000000*edgeCost T P 1+43767032782/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 855389*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 634972*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 758 18 116 157440 116219520 (116126650/1000000*edgeCost T P 1+48757888060/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 634972*edgeCost T P 1 := (lt_of_not_ge hR).le
  have hv := step 792 17 111 166819 129000648 (111141415/1000000*edgeCost T P 1+51796656228/1000000*edgeCost S P 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
      (by norm_num [grantSize]; linarith only [hc,h₀,hL])
  linarith only [hv,h₀,h₂]
theorem trace_forward (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) = 2) : jetMass P ≤ edgeCost S P 1 := by
  have he := trace_area hp hd ht hi (.inl rfl)
  rwa [segment,←S_varied] at he
end Iris71.Certificate.Corridor.Section
end
end
end

section
-- Source module RevisedProject
section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {l₀ : Projection} {j₁ : Bin}
open MvPolynomial (pderiv)
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable (l₀)
variable {s r₁ : ℚ} {n : ℕ}
theorem surface_probe (q : Weigh N G C) (hp : P.IsPrime) (hi : independent l₀.e P)
    (hd : dim P = 2) (h : OneLight P) : Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)) := by
  letI := (l₀.prime hp hi).comap l₀.π
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi',hw⟩ : ∃ i, pderiv i f ∉ P ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  have hc := l₀.center hp hi
  refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
    (fun j _ => q.high j) (by rw [he,hc,hd];decide) (r:=1) (by rw [hc];exact l₀.dimension hp hi) rfl ?_
  · apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint,hc]
    · rwa [ker_geomPoint,hc]
  erw [exp_erase N.w (mem_univ i)]
  rw [he,hc,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem surface_depth {M₁ : Ideal (MvPolynomial (Fin 4) (Generic 1))}
    (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (ht : Later N C P 1 z s b r₁) (a : ℚ)
    (hm : M₁.IsPrime) (h : M₁ < l₀.image P) (hu : dim M₁ < 4) :
    childFloor a z s r₁ (dim M₁) ≤ height N l₀.π (unitC C) M₁ := by
  have hl := l₀.lift_strict hp hi h
  have hh := dim_strict (hm.comap l₀.π) hl hp.ne_top
  rw [hd,l₀.shift hm] at hh
  have h₀ : 2 ≤ dim M₁ := by omega
  interval_cases he : dim M₁
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
  exact ht.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
theorem edge_eq (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
    deg (l₀.image P) l₀.D = 88024 * edgeCost l₀.u P 1 := by
  have he := l₀.dimension hp hi
  rw [hd] at he
  have hj : dim (l₀.image P) = 1 := Nat.succ.inj he
  have hf := jet_good.mul (l₀.gv.pow l₀.m)
  have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
  rw [deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
  rw [mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
    mixed_plus (L:=[l₀.u]) (by simpa [ProperList] using l₀.gu) hd.le hf l₀.gu,
    hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
  unfold Projection.image
  ring
end Projected
def sideCost (l : Projection) (E : ℚ) (P : Ideal R) := edgeCost l.u P 1 / (4*l.β*Dual.V*E^2)
def sideRent (l : Projection) (E : ℚ) (P : Ideal R) := (median-beginAt)*sideCost l E P
structure Side (N : Net Ω (Fin 5)) (C : ℕ) (j₁ : Bin) (l : Projection) (P : Ideal R) : Prop where
  pick : Pick N C (gateTime j₁) P
  size : dim P = 2
  light : OneLight P
  free : independent l.e P
  edge : deg (l.image P) l.D = 88024 * edgeCost l.u P 1
theorem side_left (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 3)
    (hh : OneLight P) : Side N C j₁ firstProjection P := by
  have hi : independent firstProjection.e P := independent_slotsS h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 4)
    (hh : OneLight P) : Side N C j₁ secondProjection P := by
  have hi : independent secondProjection.e P := independent_slotsT h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable (q₀ : Side N C j₁ l₀ P)
include q₀
theorem cost_nn (he : 0 < E) : 0 ≤ sideCost l₀ E P := by
  have := l₀.β_pos
  have := Dual.V_pos
  exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn (he : 0 < E) : 0 ≤ sideRent l₀ E P :=
  mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
theorem price_eq (hs : ScaleEq G C E) :
    sideCost l₀ E P * (l₀.W:ℚ) / unitC C ^ (4-1) * (↑(C*G^2:ℕ):ℚ) =
      deg (l₀.image P) l₀.D := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have he := hs.large
  have hb := l₀.β_pos
  have hv := Dual.V_pos
  rw [q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  field_simp
theorem site (q : Weigh N G C) (hs : ScaleEq G C E) (a : ℚ) :
    Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
      (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)) := by
  have ht := q₀.pick.later (by rw [q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
  rw [rankKid,q₀.size,show 2-1=1 from rfl] at ht
  have hp := q₀.pick.prime
  exact ⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
    ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
    (l₀.height_eq hp q₀.free).le.trans ht.1,fun _ => Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Certificate.Corridor.Section
end
end
end

-- Source module RevisedDuplex
section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {ls : List Bin} {limit : ℕ}
variable {i j : Bin} {k f : ℕ} {p₁ : Projection} {L : Layers (value M)}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_control (s : Selection N G C E L f ls i j)
    (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (I₀ : Finset (Ideal R)) (u ℓ : Ideal R → ℚ)
    (hn : ∀ a ∈ I₀, Pick N C (gateTime j) a ∧ independent p₁.e a ∧ rankKid a ≤ 1)
    (hq : ∀ a ∈ I₀, ∀ t : ℚ, Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
      (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
    (hh : ∀ a ∈ I₀, 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000)) :
    (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range s.located.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
  have hw : p₁.AtClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
      (∑ a ∈ I₀, share (value 170000) (rankKid a) (ℓ a) (u a)) := by
    intro i₀ hi hR j₀ d hj he hd hu
    refine hF.clock.child_layer_clock (L:=p₁.image) (U:=I₀) (q:=u) (k:=rankKid) (ℓ:=ℓ)
      hj hd he hu hg hc (h₁.trans h₂) (Dual.val_nn _)
      (fun a ha b hb h => (hn a ha).1.antichain (hn b hb).1
        (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h))
      ?_ (fun a ha => (hn a ha).2.2) (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2.trans hmon)
    intro a ha
    rw [hd.volume]
    exact hq a ha _
  by_contra! hu
  apply s.located.upper
  have hw' := hw.weaken hg hc hu
  rcases hp with rfl|rfl
  · exact Or.inl hw'
  exact Or.inr hw'

theorem span_stop (ht : median < value i.stop) : median-beginAt ≤ value (i.stop-215000) := by
  have hc : 215000 ≤ i.stop := Dual.val_le.mp (begin_lt.trans ht).le
  refine (sub_le_sub ht.le le_rfl).trans ?_
  unfold beginAt value rat
  rw [Nat.cast_sub hc,sub_div]

theorem side_receipt (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, sideRent p₁ E a) < rat 200 i.hi := by
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hc := clock_control s hp hF A₀ (sideCost p₁ E) (fun _ => median-beginAt)
    (fun a ha => ⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
    (fun a ha t => by rw [he a ha]; exact (hs a ha).site s.survey.weights s.survey.scale t)
    (fun _ _ => ⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
  apply lt_of_eq_of_lt _ hc
  apply sum_congr rfl
  intro a ha
  rw [he a ha]
  rfl

theorem side_total (s : Selection N G C E L f ls i j)
    (ht : median < value i.stop) (hp : p₁ = firstProjection ∨ p₁ = secondProjection)
    (hF : Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
    (hs : ∀ a ∈ A₀, Side N C j p₁ a) :
    (∑ a ∈ A₀, edgeCost p₁.u a 1) ≤ rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt) := by
  have hh := (side_receipt s ht hp hF hs).le
  simp only [sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
  have hu := (div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
    (pow_pos s.survey.scale.large _))).mp hh
  rw [mul_comm] at hu
  exact (le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu

theorem Regular.joined (reg : Regular N C i j g w₀ Γ Δ cut) (s : Selection N G C E L f ls i j)
    (hs : ∀ a ∈ A₀, Side N C j firstProjection a) (hn : ∀ a ∈ A₀, ¬ Surface a) :
    reg.children.due firstProjection E + (∑ a ∈ A₀, sideRent firstProjection E a) < rat 200 i.hi := by
  let J₀ := kids Δ cut
  let R₀ := J₀ ∪ A₀
  let ℓ (a : Ideal R) := if a ∈ A₀ then median-beginAt else reg.children.hours a
  let y (a : Ideal R) := if a ∈ A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
  have he (a) (ha : a ∈ A₀) : rankKid a = 1 := by rw [rankKid,(hs a ha).size]
  have hdis : Disjoint J₀ A₀ := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    have h := (reg.kid ha).2.2.2
    rw [he a hx] at h
    exact hn a hx ((h.resolve_left (by omega)).2)
  have hq (a) (ha : a ∈ R₀) : Pick N C (gateTime j) a ∧ independent firstProjection.e a ∧ rankKid a ≤ 1 := by
    rcases mem_union.mp ha with h|h
    · have hh := (reg.kid h).2.2.2
      exact ⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
    exact ⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
  have hℓ (a) (ha : a ∈ R₀) : 0 ≤ ℓ a ∧ ℓ a ≤ value (i.stop-215000) := by
    unfold ℓ
    split <;> rename_i h
    · exact ⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
    have ht := (mem_union.mp ha).resolve_right h
    exact ⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
  have hh := clock_control s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
    intro a ha t
    by_cases h : a ∈ A₀
    · simp only [ℓ,y,if_pos h,he a h]
      exact (hs a h).site s.survey.weights s.survey.scale t
    simp only [ℓ,y,if_neg h]
    have ht := (mem_union.mp ha).resolve_right h
    exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
      (reg.children.later a ht) t) hℓ
  apply lt_of_eq_of_lt _ hh
  rw [show R₀ = J₀ ∪ A₀ from rfl,sum_union hdis]
  congr 1
  · unfold Auction.Children.due
    apply sum_congr (show reg.children.nodes = J₀ from rfl)
    intro a ha
    have hn := Finset.disjoint_left.mp hdis ha
    simp only [ℓ,y,if_neg hn]
    rfl
  apply sum_congr rfl
  intro a ha
  simp only [ℓ,y,if_pos ha,he a ha]
  rfl
end Iris71.Certificate.Corridor.Section
end
end
end
end

section
section
section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
theorem Late.threeJets (hl : Late N C z P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem uniform (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5)
    (hl : ∀ i ∈ A₀, Late N C D.gate i d median)
    (hp : ∀ i ∈ A₀, Nonempty (Probe N whole i 5 (normal5 b₁ G C d))) :
    (∑ i ∈ A₀, area5 i d) ≤ house*D.slope^(5-d-b₁)*D.blend (markAt d) / width5 D.cut d median := by
  have hg : D.cut < D.gate := (Settlement.Frame.ordered s).2.1
  have hc : median < D.cut := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans s.2.2.2.1
  have hz := hc.trans hg
  have ht := s.2.2.2.2.1
  have hv := mark_le hz hd
  have hn : 0 ≤ markAt d := by
    have h₀ := lastAt_pos.le
    have h₁ := h₀.trans last_lt.le
    interval_cases d <;> first | exact le_rfl | exact h₀ | exact h₁
  have hh := Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
    (z:=fun _ => markAt d) (q:=fun i => fiveCost b₁ D.slope i d)
    (k:=fun _ => d) (y₀:=fun _ => stair D.gate median)
    (ℓ:=fun i => fiveCost b₁ D.slope i d * width5 D.gate d median) (fun _ => 0) ss.five
    (fun i hi j hj h => prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
      (by rw [(hl i hi).dimP,(hl j hj).dimP]))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha _ _ => reach hz hd le_rfl ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ j _ _ hj => under hz hz.le j hj)
    (fun _ _ => Or.inl rfl) hn hv
    (fun i _ => mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
    (fun _ _ => le_rfl) ht hm
    (fun a ha i _ => by rw [mul_zero,add_zero];exact (stair_eq hz hd hz.le ha _).le)
  simp only [sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
  have hx : 0 < D.mass-D.gate+1673/10000*(D.gate-markAt d) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
  have hu := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact hh :
      ((∑ i ∈ A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
        (D.mass-D.gate+1673/10000*(D.gate-markAt d)) ≤ 1673/10000)
  have hw : width5 D.cut d median ≤ width5 D.gate d median := by
    have hp := lastAt_pos
    have hq := hp.trans last_lt
    have hr := hq.trans begin_lt
    have h₁ := sub_pos.mpr last_lt
    have h₂ := sub_pos.mpr (last_lt.trans begin_lt)
    have h₃ := sub_pos.mpr begin_lt
    interval_cases d <;> simp only [width5] <;>
      apply mul_le_mul_of_nonneg_left <;> first | positivity | linarith only [hg]
  apply (le_div_iff₀ (width5_pos hc le_rfl _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _ => area5_nn i d)))
  rw [div_mul_eq_mul_div] at hu
  rw [mul_comm (house*_)]
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu

theorem line_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 1 median) :
    (∑ i ∈ A₀, area5 i 1) ≤ D.lines := by
  have hh := uniform ss s hm (by decide : 1 ≤ 2) (by decide : 1+1 ≤ 5) hl
    (fun i hi => (hl i hi).threeJets ss.weights)
  simp only [width5,markAt,show lastAt = Settlement.last by norm_num [lastAt,Settlement.last],
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh

theorem surface_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 2 median) :
    (∑ i ∈ A₀, area5 i 2) ≤ D.surfaces := by
  have hh := uniform ss s hm (by decide : 2 ≤ 2) (by decide : 2+0 ≤ 5) hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))
  simp only [width5,markAt,
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh
end Iris71.Certificate.Corridor.Section
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem jet_low_dim (hp : P.IsPrime) (hv : Nonconstant P 0) (hm : P ≤ stamp g w₀ z₀) :
    1 ≤ dim (jetIdeal P) := by
  have ht : (jetIdeal P).IsPrime := hp.comap _
  have hs : (jetIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  by_contra! hd
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
  let f : JetRing := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 0)
  have hw (D₀ : Ideal R) : f ∈ jetIdeal D₀ ↔ shiftCoord 0 (point g w₀ z₀) ∈ D₀ := by
    rw [jetIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
theorem Late.line_others (hl : Late N C D.gate P 1 median) (ss : WindowSurvey N G C D.slope rows)
    (s : D.safe cost) (hm : D.mass < value M) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hb : ¬ Line P) : (Γ.card:ℚ) ≤ 61/10 * area5 P 1 := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ : 1 ≤ 61/10 * area5 P 1 := by linarith only [h₀]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₁
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₁
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₁
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₁
  have hn : ¬TwoLight P := fun h => hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
  have hv' := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hd := le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
  have hu := jet_cost hl.prime hn (hl.dimP.trans hd.symm)
  rw [hl.dimP] at hu
  have h₂ : area5 P 1 ≤ 8700000000000 := by
    have hh := line_limit (A₀:={P}) ss s hm (by simpa using hl)
    simp only [sum_singleton] at hh
    obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
    norm_num [Settlement.scale] at hs
    linarith only [hh,hs]
  norm_num [p7000] at hu
  have hc := jet_count pk ht.high hs hl.prime hd hz (by linarith only [hu,h₂])
  linarith only [h₀,hu,hc]
theorem Assignment.lines (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C (e/1000) rows) (s : (Settlement.mkFrame M e i₁ j₁).safe cost)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) :
    ((failsLine Γ cut).card:ℚ) ≤ 33/1000*Settlement.scale := by
  let D := Settlement.mkFrame M e i₁ j₁
  have hgate : median < D.gate := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
  have hm := Settlement.Frame.mass_upper s
  let B₀ := failsLine Γ cut
  let R₀ := B₀.image cut
  have hh (P) (hP : P ∈ R₀) : Late N C D.gate P 1 median ∧ ¬Line P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    have h := (sel.has z hz).late hgate (by omega)
    rw [hd] at h
    exact ⟨h,hb⟩
  have hl := line_limit (A₀:=R₀) ss s hm (fun i hi => (hh i hi).1)
  rw [←fiber_sum (I₀:=R₀) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  calc
    _ ≤ ∑ i ∈ R₀, 61/10 * area5 i 1 := sum_le_sum fun i hi =>
      (hh i hi).1.line_others ss s hm pk ht (fun _ hz => hs (fiber_mem.mp hz).1)
        (sel.fiber_on hs) (hh i hi).2
    _ ≤ _ := by
      rw [←mul_sum]
      obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {h : ℕ} {D : Settlement.Frame}
theorem still_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h) :
    (Γ.card:ℚ) ≤ Ruling.Tuned.trimRate 84201 * jetMass P ^ 3 := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hnz : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
  rw [hh] at hx ⊢
  exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h => hz z h _ hv)

theorem defective (hp : P.IsPrime) (hd : dim P = 2) (hm : ¬ TwoLight P)
    (hj : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 264940000000000000 = Δ.card) (ht : Span72 h)
    (h₁ : area5 P 2 ≤ D.surfaces) (h₂ : D.surfaces < 11*Settlement.p) :
    (Γ.card:ℚ) ≤ D.rate * area5 P 2 := by
  have hm' := jet_cost hp hm (hd.trans hj.symm)
  rw [hd] at hm'
  have hx := jetMass_nn P
  have hp₀ : 0 < Settlement.p := by norm_num [Settlement.p]
  have he : jetMass P ≤ D.surfaces/Settlement.p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [mul_comm]
    exact hm'.trans h₁
  have hy : jetMass P < 11 := he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
  have hv := still_static hp hj hz hs hy pk hn ht
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
  rw [←pow_succ] at hb
  have hr : 16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p ≤ D.rate :=
    le_max_right _ _
  have hc : Ruling.Tuned.trimRate 84201 ≤ 16/10000*Settlement.scale := by
    norm_num [Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
  calc
    _ ≤ _ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num [Settlement.scale] : (0:ℚ) ≤ 16/10000*Settlement.scale)
    _ = (16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P) := by field_simp
    _ ≤ _ := mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
      ((show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left _ _))

def includeSide (P : Ideal R) : Prop := Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (J : Ideal R) := 14860000000 * edgeCost S J 1 + 29300000 * edgeCost T J 1
def budgetSide (D : Settlement.Frame) (J : Ideal R) :=
  D.rate * area5 J 2 + if includeSide J then bothFees J else 0

theorem surplus (hp : P.IsPrime) (hd : dim P = 2)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hn : 264940000000000000 = Δ.card)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hb : ¬ Surface P)
    (ha : area5 P 2 ≤ D.surfaces) (hc : D.surfaces < 11*Settlement.p)
    (h₅ : includeSide P → edgeCost S P 1 ≤ 3160590)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 35650000) :
    (Γ.card:ℚ) ≤ budgetSide D P := by
  have h₀ := area5_floor hp hd
  have h₃' := area5_nn P 2
  have ht' := edge_nn (d:=1) T_good hd
  have hs' := edge_nn (d:=1) S_good hd
  have h₁ : D.rate * area5 P 2 ≤ budgetSide D P := by
    apply le_add_of_nonneg_right
    split
    · unfold bothFees; positivity
    exact le_rfl
  have h₄' : 14175 * area5 P 2 ≤ D.rate * area5 P 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
  have h₂ : 1 ≤ budgetSide D P := by norm_num at h₀; linarith only [h₀,h₁,h₄']
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have hh₀ : P ≤ stamp g w₀ z := fun _ h => hz z hz' _ h
  have he := jet_low_dim hp hv hh₀
  have hj := (jet_dimension hp).1.trans hd.le
  by_cases hh : TwoLight P
  · have hi : includeSide P := ⟨h₃,h₄,two_one hh⟩
    have h₇ : seedIdeal P ≠ ⊥ := fun h => hb ⟨hp,hd,h,hv,hh⟩
    have hf : pEquation ∉ P := by
      intro he
      have hx := (graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
      norm_num [p7000] at hx
    have hu := edge_charge (d:=1) hp hd h₇ hf hz
    rw [budgetSide,if_pos hi,bothFees]
    norm_num [p7000] at hu
    linarith only [hu,ht',hs',h₄',h₃']
  by_cases hf : dim (jetIdeal P) = 2
  · exact (defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg =>
    have hy := seed_price (n:=p7000) hp (by rw [hd,h₈]) (.inr ⟨rfl,hL⟩)
    rw [hd] at hy
    norm_num [p7000,Settlement.B] at hy
    norm_num [Settlement.p] at hc
    have ht' := jet_count pk ht.high hs hp h₈ hz (by linarith only [ha,hc,hy])
    linarith only [hy,ht',h₄',h₁,h₃']
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,if_pos hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hp hd h₈ hI
    have hu := jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₄',h₃',hv',ht',hs']
  have hu := broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
  linarith only [hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement

def screen (d : Settlement.Frame) :=
  house*d.slope^2*(1673/10000) ≤
    40000000 * (d.mass-d.gate+1673/10000*(d.gate-d.stop)) * (d.gate-d.stop) ∧ d.surfaces < 11*Settlement.p
instance (d : Settlement.Frame) : Decidable (screen d) := by unfold screen;infer_instance
def checkList (ls : List Bin) (M e : ℕ) :=
  ls.all fun i => ls.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check (k M e : ℕ) := checkList (lane k) M e
theorem certified0 : check 0 11912438 15959 = true := by decide +kernel
theorem certified1 : check 1 12176043 16374 = true := by decide +kernel
theorem certified2 : check 2 12559854 17555 = true := by decide +kernel
theorem certified3 : check 3 12096628 16095 = true := by decide +kernel
theorem certified4 : check 4 13706000 10751 = true := by decide +kernel
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified (h m : ℕ) : check (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
  split_ifs
  · exact certified0
  · exact certified1
  · exact certified2
  · exact certified3
  · exact certified4
variable {k e f : ℕ} {i j : Bin} {L : Layers (value M)}
variable {ls : List Bin} {limit : ℕ}
theorem envelope (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    (mkFrame M e i j).surfaces < 11*Settlement.p := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  exact hw.2

theorem pay_interval (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true) :
    Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
  have he : i.lo = j.lo ∨ i.hi = j.lo := s.located.adjacent.imp (fun h => congrArg Bin.lo h) id
  have hw : screen (mkFrame M e i j) := by simpa only [ite_eq_left he,decide_eq_true_eq] using h
  obtain ⟨_,_,h₀,h₁,_⟩ := Frame.ordered hs
  exact ⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  lineBill (kids (keepOnly N C i Γ cut) cut) (fun a => closeTime i N C (seating N C i a))

def paid (d : Settlement.Frame) := d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (sel : Assignment N C (gateTime j) g w Γ cut) {h : ℕ}
    (u : Ruling.Tuned.Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (loss : ℚ)
    (hl : (mkFrame M e i j).trim ≤ loss)
    (hw : TagShadow N C (gateTime j) (304/100) → ceilingFee (mkFrame M e i j) ≤ loss) :
    ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
      paid (mkFrame M e i j)+loss := by
  let d := mkFrame M e i j
  have hd : d.safe limit := hs
  have hwin := pay_interval s hs ok
  have hs₀ : median < value i.stop := by
    have h₀ := hd.2.2.1
    change mid < value i.stop at h₀
    exact lt_of_eq_of_lt (by norm_num [median,mid,value,rat]) h₀
  have hsg : value i.stop < gateTime j := hwin.order
  have hgd : gateTime j < d.mass := hd.2.2.2.2.1
  have hμ : d.mass < value M := Frame.mass_upper hs
  have h₀ : house*d.slope^3/(lastAt*beginAt*median*gateTime j) ≤ d.j*scale := by
    have hx : lastAt = Settlement.last := by norm_num [lastAt,Settlement.last]
    have hy : beginAt = Settlement.start := by norm_num [beginAt,Settlement.start,value,rat]
    have hz : median = Settlement.mid := by norm_num [median,Settlement.mid,value,rat]
    rw [hx,hy,hz]
    exact Frame.points_allow hd
  have h₁ : 2*(house*d.slope^2*710000000/(gateTime j-lastAt)) ≤ d.j*scale := by
    rw [show lastAt = Settlement.last by norm_num [lastAt,Settlement.last]]
    exact Frame.curves_allow hd
  have hx := (sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
    (p₁:=d.firstPay) (by
      change d.firstPay*scale ≤ d.j*scale*((d.mass-d.gate)/d.mass)
      unfold Frame.firstPay
      exact le_of_eq (by ring)) (Frame.blend_first hd)
  obtain ⟨hₐ,hb,hc⟩ := Frame.reserve_allow hd
  have hy := sel.quick_bill s.survey hsg.le
    (fun _ hP ha _ ht hz => hP.others s.survey hwin u hh ht hz ha)
    hgd hμ hₐ hb hc (w:=d.secondPay) (by
      change d.secondPay ≤ d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
      unfold Frame.secondPay
      exact le_of_eq (by ring)) (Frame.blend_second hd)
  have hz := divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
  rw [div_le_iff₀ Frame.scale_pos] at hz ⊢
  change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
    d.j*d.blend 0*scale at hx
  change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
    d.reserve*d.blend d.stop*scale at hy
  change ((divisors Γ cut).card:ℚ) ≤ (d.pay*loadFour Γ cut d.slope+loss)*scale at hz
  change _ ≤ (paid d+loss)*scale
  unfold paid
  unfold Frame.pay at hz
  linarith only [hx,hy,hz]
end Iris71.Certificate.Corridor.Section
end
end
end

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {ls : List Bin} {limit : ℕ}
variable {i j : Bin} {k f h e : ℕ} {L : Layers (value M)} {I₀ : Finset (Ideal R)} {box : Ideal R → Finset K}
def supplement (I₀ : Finset (Ideal R)) := I₀.filter includeSide
structure Irregular (N : Net Ω (Fin 5)) (C : ℕ) (j : Bin) (I₀ : Finset (Ideal R)) : Prop where
  pick : ∀ J ∈ I₀, Pick N C (gateTime j) J
  dimP : ∀ J ∈ I₀, dim J = 2
  non : ∀ J ∈ I₀, ¬ Surface J
namespace Irregular
variable (q₀ : Irregular N C j I₀)
include q₀
theorem left (h : J ∈ supplement I₀) : Side N C j firstProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right (h : J ∈ supplement I₀) : Side N C j secondProjection J := by
  obtain ⟨h,hs,hv,ht⟩ := mem_filter.mp h
  exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late (sd : median < gateTime j) (h : J ∈ I₀) : Late N C (gateTime j) J 2 median := by
  have he := (q₀.pick J h).late sd (q₀.dimP J h).le
  rwa [q₀.dimP J h] at he
theorem toll (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card)
    (hs : ∀ J ∈ I₀, box J ⊆ Γ) (hz : ∀ J ∈ I₀, On g w₀ J (box J)) :
    (∑ J ∈ I₀, ((box J).card:ℚ)) ≤
      ((∑ i' ∈ supplement I₀, sideRent firstProjection ((e:ℚ)/1000) i') +
       (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let D := Settlement.mkFrame M e i j
  have hc := envelope s hd ok
  have hdt : D.safe limit := hd
  have h₀ : median = Settlement.mid := by norm_num [median,value,rat,Settlement.mid]
  have h₁ : beginAt = Settlement.start := by norm_num [beginAt,value,rat,Settlement.start]
  have h₂ : firstProjection.β = Settlement.B := by norm_num [firstProjection,Projection.β,Settlement.B]
  have h₃ : secondProjection.β = Settlement.A := by norm_num [secondProjection,Projection.β,Settlement.A]
  have h₄ : median < value i.stop := lt_of_eq_of_lt h₀ hd.2.2.1
  have h₅ : median < gateTime j := h₄.trans (Settlement.Frame.ordered hd).2.2.1
  have hx : (∑ i ∈ supplement I₀,edgeCost S i 1) ≤ D.left := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
      s.survey.left (fun _ h => q₀.left h)
    rw [h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have hy : (∑ i ∈ supplement I₀,edgeCost T i 1) ≤ D.right := by
    have hu := side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
      s.survey.right (fun _ h => q₀.right h)
    rw [h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
    exact hu
  have he : (∑ J ∈ I₀,area5 J 2) ≤ D.surfaces :=
    surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h => q₀.late h₅ h)
  obtain ⟨_,_,_,_,_,_,hl,hr,_⟩ := hdt
  have hs' (J) (hJ : J ∈ I₀) (hi : includeSide J) : J ∈ supplement I₀ := mem_filter.mpr ⟨hJ,hi⟩
  have hh : (∑ J ∈ I₀, ((box J).card:ℚ)) ≤ ∑ J ∈ I₀, budgetSide D J := by
    apply sum_le_sum
    intro a ha
    apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
      ((single_le_sum (f:=fun J => area5 J 2) (fun _ _ => area5_nn ..) ha).trans he) hc
    · exact fun h => (single_le_sum (f:=fun J => edgeCost S J 1)
        (fun _ hj => edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
    exact fun h => (single_le_sum (f:=fun J => edgeCost T J 1)
        (fun _ hj => edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
  have hy' := mul_le_mul_of_nonneg_left he (show 0 ≤ D.rate from
    (show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left ..))
  let coeff := (Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
  have hpay : (∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)*Settlement.scale =
      coeff * ∑ a ∈ supplement I₀, edgeCost S a 1 := by
    simp only [sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
    change (Settlement.mid-Settlement.start)*((∑ a ∈ supplement I₀,edgeCost S a 1)/
      (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale = _
    unfold coeff;ring
  have hnon : 0 ≤ ∑ a ∈ supplement I₀, edgeCost S a 1 :=
    sum_nonneg fun a ha => edge_nn S_good (q₀.left ha).size
  have hex : (14860000000-coeff)*(∑ a ∈ supplement I₀, edgeCost S a 1) ≤ D.extra :=
    mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
  simp only [budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
  change _ ≤ ((∑ a ∈ supplement I₀, sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
  rw [add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
  unfold supplement at *
  linarith only [hh,hy',hex,hy]
end Irregular

def spill (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ a ∈ supplement ((failsSurface Γ cut).image cut), sideRent firstProjection E a

theorem Assignment.irregular (sel : Assignment N C (gateTime j) g w₀ Γ cut) :
    Irregular N C j ((failsSurface Γ cut).image cut) := by
  have hh (P) (hP : P ∈ (failsSurface Γ cut).image cut) :
      Pick N C (gateTime j) P ∧ dim P = 2 ∧ ¬Surface P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    exact ⟨sel.has z hz,hd,hb⟩
  exact ⟨fun i h => (hh i h).1,fun i h => (hh i h).2.1,fun i h => (hh i h).2.2⟩

theorem Assignment.surfaces (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hd : (Settlement.mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hn : 264940000000000000 = Γ.card) :
    ((failsSurface Γ cut).card:ℚ) ≤
      (spill Γ cut (e/1000) + (Settlement.mkFrame M e i j).irregular)*Settlement.scale := by
  let B₀ := failsSurface Γ cut
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  rw [←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz => hs (fiber_mem.mp hz).1)
    (fun _ _ => sel.fiber_on hs)

theorem Regular.net_credit (reg : Regular N C i j g w₀ Γ Δ cut)
    (s : Selection N G C E L f ls i j) :
    0 ≤ spill Γ cut E ∧ reg.children.due firstProjection E + spill Γ cut E < rat 200 i.hi := by
  have h := reg.toAssignment.irregular
  exact ⟨sum_nonneg (fun _ hx => (h.left hx).rent_nn s.survey.scale.large),
    reg.joined s (fun _ hx => h.left hx) (fun a hx => h.non a (mem_filter.mp hx).1)⟩
end Iris71.Certificate.Corridor.Section
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Finset Settlement Iris71.Dual
open scoped Classical
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {s : Scheme}

def spare (k : ℕ) := (lane k).all fun i => decide (100000000 ≤ (fees k i).main)
theorem spare_value {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ lane k) : 1 ≤ value (fees k i).main := by
  have h : spare k = true := by interval_cases k <;> decide +kernel
  have hv : 100000000 ≤ (fees k i).main := of_decide_eq_true (List.all_eq_true.mp h i hi)
  exact (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr hv)

theorem combined {upper : ℕ} {x : ℚ} {y : ℕ} (hc : s.Covers I r)
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => a.collect (r i))).sum) ≤ budget y) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main * upper * 500000 + y) := by
  have hu := sum_le_sum hc.2
  unfold Scheme.charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget y = budget (s.main * upper * 500000 + y) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem weighted {k M e : ℕ} {i j : Bin} {card : ℕ} {x : ℚ}
    (hk : k ≤ 4) (hi : i ∈ lane k) (hj : j ∈ lane k) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : testWindow k M e = true)
    (hc : (fees k i).Covers I r)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame M e i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame M e i j)) ∧
      (∀ b ∈ (fees k i).lots, b.Trim (group k i) I r)) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have hu (y : ℕ) := combined (y:=y) hc (spare_value hk hi) hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (price k i) := by
      rw [← hv.1]
      exact hu _ (Scheme.total_lots hc.1 hv.2)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hw := adjust_of_test ok hi hj hadj
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget ((fees k i).thin (group k i) i.hi) :=
    hu _ (lots_trim hc.1 hv.2 ht)
  unfold adjust at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
end

set_option autoImplicit false
section
set_option maxRecDepth 16000
noncomputable section
namespace Atlas71.Lift.Mixed7112
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical

open Paired7101
open Koala73.Slices.Soft.Twist (σ)

variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a h : ℕ} {w : K}

set_option maxHeartbeats 2200000 in
theorem simultaneous_tight (c : Chord r g t B V F a w)
    (lo : 951 ≤ h) (hi : h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h ∧ a ≤ B.natDegree) (cap : h ≤ 5505) :
    ∃ m ≤ h, ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m →
      HasMixedLift g w t h τ C := by
  let nh := min h B.natDegree
  have hd : nh ≤ h := min_le_left _ _
  have hh : h ≤ 2*nh := by unfold nh; omega
  obtain ⟨D,hc,hn,hr,m,hm,b⟩ := lift_charts c (show nh ≤ B.natDegree from min_le_right _ _)
  have hdeg : ∀ z ∈ t, (g z).natDegree ≤ 131071+(2*nh-h) := by
    intro z hz
    have hg := c.degree z hz
    unfold nh
    omega
  refine ⟨m,hm.trans hd,fun C τ hl hu ht =>
    ⟨by omega,hu,nh,hd,hh,by omega,hdeg,D,hc,hn,hr,nh-m,by omega,?_⟩⟩
  intro i
  obtain ⟨R,M,S,h₀,h₁,h₂,h₃,h₄,h₅⟩ := b i
  exact ⟨R,M,S,h₀,h₁,h₂.trans (by omega),h₃,h₄,h₅⟩

end Atlas71.Lift.Mixed7112
end
end

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem joint_peak (ht : h ≤ 1165) (hl : 1024 ≤ h) (hu : h ≤ 5505)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1165 → 0 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  have hl0 : 1004 ≤ h := by omega
  have he0 : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h := by omega
  obtain ⟨m,hm,sharp⟩ := Mixed7112.simultaneous_tight ch (show 951 ≤ h by omega) (by omega) hu
  have lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
    fun C τ h₁ h₂ h₃ => sharp C τ h₁ h₂ (by omega)
  refine ⟨m,hm,?_,fun _ _ => Sextic.Uniform.Catalog.schedule.components hl ht hm ch agree he0 lif,sharp⟩
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  have hp := samples72 ch agree he0 (show 970 ≤ h by omega) hu hs
  rw [show tightBand h m = true by unfold tightBand;exact decide_eq_true ⟨ht,Nat.zero_le _⟩]
  by_cases b : 17 ≤ planeB F
  · exact Uniform.Catalog.schedule.price hl ht hm hx hy ha ha' b hb' on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  have upper : planeB F ≤ 16 := by omega
  by_cases small : m ≤ 820
  · exact Uniform.Catalog.small_price hl ht hm small hx hy ha ha' hb upper on₀ hp
      (weight_nn72 h) (weight_ceiling hu) hs ch agree he0 lif law graph light (weight_rate h).le
  by_cases hor : Wide.Orthogonal F H
  · exact Wide.Catalog.Lane.price hor Wide.Catalog.schedule hl hl0 ht (by omega) hm (by omega)
      hx hy ha ha' hb upper on₀ hp (weight_nn72 h) (weight_ceiling hu)
      hs ch agree he0 lif law graph light (weight_rate h).le
  have narrow := Wide.Catalog.small_price hor hl ht hx hy ha' (by omega) on₀ hs ch agree he law graph light
  refine lt_of_lt_of_le narrow (Nat.mul_le_mul_right _ ?_)
  unfold Catalog.charge
  split_ifs <;> omega

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}

def remain (price : ℚ) (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) (count : ℚ) : Prop :=
  ((keepOnly N C i Γ cut).card:ℚ) ≤ count*scale + (jobs N C i Γ cut + price*scale)

variable {ls : List Bin} {limit : ℕ}
theorem Assignment.balance (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f ls i j)
    (hs : (mkFrame M e i j).safe limit) (ok : checkList ls M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card)
    {count price : ℚ} (short : remain price N C i Γ cut count)
    (hp : price ≤ (mkFrame M e i j).fixedCharge) :
    (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (mkFrame M e i j).bill ∨
      (TagShadow N C (gateTime j) (304/100) ∧
        (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + Auction.wide (mkFrame M e i j)) := by
  let d := mkFrame M e i j
  have h₁ := sel.lines s.survey hs u hh
  have h₂ := sel.surfaces s hs ok u hh hn
  have summary (r : ℚ) (hr : d.trim ≤ r) (ht : TagShadow N C (gateTime j) (304/100) → ceilingFee d ≤ r) :
      (Γ.card:ℚ)/scale ≤ count + spill Γ cut (e/1000) + (d.bill - d.trim + r) := by
    have charge := cost_bound s hs ok sel u hh hn r hr ht
    have cover := sel.cover i
    change _ ≤ paid d+r at charge
    rw [div_le_iff₀ Frame.scale_pos] at charge ⊢
    rw [add_mul,add_mul]
    unfold remain at short
    unfold paid at charge
    unfold Frame.bill
    change _ ≤ (spill Γ cut (e/1000) + d.irregular)*scale at h₂
    have hx : price*scale ≤ d.fixedCharge*scale := mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
    linarith only [charge,short,cover,h₁,h₂,hx]
  by_cases h₀ : TagShadow N C (gateTime j) (304/100)
  · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _ => le_rfl)⟩
  have hl := summary d.trim le_rfl (fun ht => (h₀ ht).elim)
  rw [sub_add_cancel] at hl
  exact Or.inl hl

structure Report (N : Net Ω (Fin 5)) (C e k : ℕ) (i j : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (e/1000) kept cut pick P).N)
  grid : ∀ a ∈ (fees k i).lots, GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
  quotes : ∀ P ∈ sponsors N C i kept cut, ∃ x : Quote,
    x.Applies (registerRow N C i (e/1000) kept cut pick P) ∧ 10000000000000000 ≤ x.score (fees k i)
  trim : TagShadow N C (gateTime j) (304/100) → ∀ a ∈ (fees k i).lots,
    a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)

theorem Report.bound (r : Report N C e k i j Γ cut) (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : check k M e = true)
    (hk : k ≤ 4) (hw : testWindow k M e = true)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : Span72 h) (hn : 264940000000000000 = Γ.card) : False := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have reg : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,r.sub.trans keep.sub,fun z hz => keep.ok z (r.sub hz)⟩
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick) := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := r.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := r.quotes b hb
    exact Quote.charge hx hv hc
  obtain ⟨hx,hq⟩ := reg.net_credit s
  rw [←reg.credit_total _ r.pick] at hq
  apply hn.le.not_gt
  apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
  rcases sel.balance s hs ok u hh hn r.debit
    (by unfold Frame.fixedCharge; split <;> norm_num) with h|⟨tag,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

def Reported72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)

theorem exclude_reported_at (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (hl : 1004 ≤ h) (hu : h ≤ 5505) (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (hm : m ≤ h) (pr : Catalog.Price5 g w t h m ∧ CommonLift g w t h m) : False := by
  have hd := passage_at (by omega) hu c agree he hm pr.2
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn

/-- The part of the upper interval left after the four non-peak panels.
The same index supplies both price bounds and the mixed layer estimate. -/
def Peak7114 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1031 ≤ h ∧ h ≤ 1165 ∧ 719 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) ∧
    (∃ c : ℕ, View.PeakPicked g w t c)

def Corner7116 : Prop :=
  ∃ (g : Decoders) (w : K) (t : Finset K) (h m : ℕ),
    Iris71.Geo.Ruling.Tuned.Agreement g w t h ∧ 264940000000000000 = t.card ∧
    1031 ≤ h ∧ h ≤ 1042 ∧ h - 35 ≤ m ∧ m ≤ h ∧
    Catalog.Tight5 g w t h m ∧ Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47246+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C)

theorem reduce_peak (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1031 ≤ B.natDegree) (liftable : 1031 ≤ B.natDegree+a) (hi : B.natDegree ≤ a + 5505) :
    Peak7114 ∨ Corner7116 := by
  let h := max 1031 (B.natDegree-a)
  have strongBase : 1031 ≤ h := by unfold h; omega
  have base : 1024 ≤ h := by unfold h; omega
  have hl : 1004 ≤ h := by unfold h; omega
  have hu : h ≤ 5505 := by unfold h; omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h; omega
  have he24 : (a+1024 ≤ B.natDegree ∧ 1024 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h; omega
  by_cases clear : 1166 ≤ h
  · obtain ⟨m,hm,h5,h6,lift⟩ := joint_prices clear hu c agree he
    exact (exclude_reported_at hcol c hn agree hl hu he hm ⟨h5.relax,.inl clear,lift⟩).elim
  have ht : h ≤ 1165 := by omega
  obtain ⟨m,hm,h5,h6,lift⟩ := Iris71.Geo.Radial.Quintic.joint_peak ht base hu c agree he24
  by_cases small : m < 719
  · exact (exclude_reported_at hcol c hn agree hl hu he hm
      ⟨h5.relax,.inr ⟨base,small⟩,fun C τ ha hb hc => lift C τ ha hb (by omega)⟩).elim
  have hs : 0 ≤ m := Nat.zero_le m
  by_cases hi1043 : 1043 ≤ h
  · have ok : peak7114.matches h m := by simp [Panel.matches,peak7114]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peak7114 h m nh := ⟨peak_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,ht,by omega,hm,h5,h6 (by omega) hs,lift,
      ⟨peak7114.cost h, view.selectPeak u⟩⟩
  by_cases shift12 : 36 + m ≤ h
  · have ok : peakShift16.matches h m := by simp [Panel.matches,peakShift16]; omega
    obtain ⟨nh,U,u⟩ := Panel.obtain_layer peak_shift_valid ok hm c agree he
      (fun C τ ha hb hc => lift C τ (by omega) hb (by omega))
    have view : View peakShift16 h m nh := ⟨peak_shift_valid,ok,Donor.hi u⟩
    exact Or.inl ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,ht,by omega,hm,h5,h6 (by omega) hs,lift,
      ⟨peakShift16.cost h, view.selectPeakShift16 u⟩⟩
  exact Or.inr ⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,strongBase,by omega,by omega,hm,h5,h6 (by omega) hs,lift⟩

theorem exclude_reported (hcol : Reported72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1166 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5505) : False := by
  let h := B.natDegree-a
  have hl : 1166 ≤ h := by unfold h;omega
  have hu : h ≤ 5505 := by unfold h;omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨cut,sel⟩ := scene.assignment
  obtain ⟨ledger⟩ := hcol scene cut sel
  exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
end
end
