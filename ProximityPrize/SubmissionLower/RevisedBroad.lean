import ProximityPrize.SubmissionLower.RevisedTrace
set_option linter.all false
set_option Elab.async false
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

theorem broad_local (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5526) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) (hz : On g w₀ P Γ)
    (u m d a₁ r : ℕ) (q : ℚ) (hd' : 2*m+2 ≤ d) (hc : d < p7000)
    (h₀ : u*d ≤ 88024) (h₁ : u*(2*m+2) ≤ 28896) (h₂ : u*a₁ ≤ 3120000+r)
    (ha : 0 < a₁) (hn : 0 < u) (hi : a₁ < Γ.card)
    (hy : 88024 * edgeCost T P 1 + (r:ℚ)*(88024/276800)*edgeCost S P 1 ≤ (u:ℚ)*q)
    (hx : 0 ≤ q) (hm : q+1 < grantSize d m a₁) :
    (Γ.card:ℚ) ≤ 263577*q := by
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
theorem broad_fee (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5526) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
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
  by_cases hR : 4349367*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 247 57 356 12631 0 (356372470/1000000*edgeCost T P 1+0/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 4349367*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1964645*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 481 29 183 68788 29967028 (183002080/1000000*edgeCost T P 1+19812241422/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1964645*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1399608*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 602 23 146 103706 59311012 (146219270/1000000*edgeCost T P 1+31330971187/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1399608*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1162497*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 656 21 134 119773 75451088 (134182927/1000000*edgeCost T P 1+36576039814/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1162497*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1013744*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 687 20 128 129203 85642461 (128128094/1000000*edgeCost T P 1+39643082448/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1013744*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 887443*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 721 19 122 142909 99917389 (122085992/1000000*edgeCost T P 1+44069774285/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 887443*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 716235*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 758 18 116 159610 117864380 (116126650/1000000*edgeCost T P 1+49447960603/1000000*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 716235*edgeCost T P 1 := (lt_of_not_ge hR).le
  have hv := step 792 17 111 173441 134245272 (111141415/1000000*edgeCost T P 1+53902490506/1000000*edgeCost S P 1)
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
