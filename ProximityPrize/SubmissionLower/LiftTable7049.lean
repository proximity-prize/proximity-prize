import ProximityPrize.SubmissionLower.LiftObtain7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftTable7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

variable {h : Class4} {m : ℕ} {e e' : Entry}

variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt 178953 M Γ}
  {Δ A₀ : Finset K} {z : ℤ}

open Koala7039.Projection (Device seen sample proved collectDevice)
open Koala7000.FloorBeforeFrob (specFrob hasseZ5 hasseZ4 coeff_hasseZ5 hasseZ4_zero specFrob_hasCap4)
open Koala7014.CascadePair (pairL0)
variable {s : Device}

variable {lo hi a₀ : ℕ} {ss : List Device}

def valid (x h : Class4) (e : Entry) : Prop :=
  let a := x.1
  let c := e.c.1
  let l := e.l
  Chamber4 a ∧ Chamber4 c ∧ Chamber4 l ∧ 1 ≤ l.1 ∧ l.1 ≤ 280 ∧ l.2.1 ≤ 66 ∧
  a.1 + a.1 + c.1 ≤ l.1 + 3 ∧
  a.2.1 + a.2.1 + c.2.1 ≤ l.2.1 + 2 ∧
  a.2.2.1 + a.2.2.1 + c.2.2.1 ≤ l.2.2.1 + 1 ∧
  a.2.2.2 + a.2.2.2 + c.2.2.2 ≤ l.2.2.2 + 3 ∧
  I4 x (opposite x) e.test UClass4 < (p7000 : ℤ) ∧ e.test.2 ≤ p7000*p7000 ∧
  Chamber4 h.1 ∧ leClass4 (scaleClass4 e.b (money e.l)) h

lemma valid_ready (v : valid x h e) : Ready x (opposite x) h e := by
  obtain ⟨hx,hc,hl,hp,hd,hr,h0,h1,h2,h3,hu,hb,hh,hrm⟩ := v
  exact ⟨⟨hx,hx,hc,hl,hp,hd,hr,h0,h1,h2,h3⟩,hu,hb,hh,hrm⟩

def followFee (x : Class4) (s : Device) : List Device → ℤ
  | [] => 0
  | u :: us =>
    let e := setup x s
    Koala7014.CascadePair.ceilDivInt (jumpFee x e.test e.stamp (setup x u).stamp) (s.r.g+1) + followFee x u us

def agrees (x h : Class4) (a₀ : ℕ) (s : Device) : List Device → Prop
  | [] => valid x h (setup x s) ∧ width x * width x * volume s < p7000 ∧
      volume s < p7000 ∧ Climbs s
  | u :: us => valid x h (setup x s) ∧ s.A < (s.m+1) * a₀ ∧ width x * volume s < p7000 ∧
      width x * width x * width x < p7000 ∧ width x * width x * volume s < p7000 ∧
      s.r.g < p7000 ∧ Up (setup x s).stamp (setup x u).stamp ∧ agrees x h a₀ u us

def certified (x h : Class4) (D a₀ k : ℕ) (s : Device) (ss : List Device) : Prop :=
  let e := setup x s
  width x * width x < p7000 ∧
  I4 x (opposite x) J0Class4 UClass4 ≤ (D : ℤ) ∧ D ≤ 140 ∧
  Carries e.c (money e.l) D ∧
  agrees x h a₀ s ss ∧
  entryFee x (opposite x) h e + followFee x s ss ≤ 10 * (k : ℤ)

instance (x h : Class4) (e : Entry) : Decidable (valid x h e) := by
  unfold valid
  dsimp only
  unfold Chamber4 leClass4 leCap4
  infer_instance

instance (v w : Stamp) : Decidable (Up v w) := by
  unfold Up grows Chamber4 leClass4 leCap4
  infer_instance

instance (s : Device) : Decidable (Climbs s) := by unfold Climbs;infer_instance

instance decAgrees (x h : Class4) (a₀ : ℕ) (s : Device) (ss : List Device) :
    Decidable (agrees x h a₀ s ss) := by
  induction ss generalizing s with
  | nil => rw [agrees]; infer_instance
  | cons u us ih =>
    haveI := ih u
    rw [agrees]
    infer_instance

instance (x h : Class4) (D a₀ k : ℕ) (s : Device) (ss : List Device) :
    Decidable (certified x h D a₀ k s ss) := by
  unfold certified
  dsimp only
  unfold Carries
  infer_instance

lemma agrees_route (b : PairBound p (imageP p) x (opposite x))
    (he : 0 < p.degreeOf 2) (hz : a₀ ≤ p.degreeOf 3)
    (src : ∀ u ∈ s::ss, seen u (sample M F)) (hg : agrees x h a₀ s ss) :
    Route M F Γ p (imageP p) x (opposite x) h (setup x s) (followFee x s ss) := by
  induction ss generalizing s with
  | nil =>
    rw [agrees] at hg
    rw [followFee]
    obtain ⟨r,h1,h2,h3⟩ := hg
    exact .final (valid_ready r) (last_device b (src s List.mem_cons_self) h1 h2 h3)
  | cons u us ih =>
    rw [agrees] at hg
    rw [followFee]
    obtain ⟨r,h0,h1,h3,hN,hk,hu,ha⟩ := hg
    have hr := valid_ready r
    obtain ⟨g,hg,hv⟩ := early_device b (src s List.mem_cons_self) he (h0.trans_le (Nat.mul_le_mul_left _ hz)) h1 hr.fits.lz h3 hN hk
    exact .next hr hg (Nat.succ_pos _) hv hu (ih (fun v hv => src v (List.mem_cons_of_mem _ hv)) ha)



def Regular (p : Poly4) (v : Fin 4 → BaseField) : Prop :=
  p ∈ pointKer4 v ∧ pderiv 2 p ∉ pointKer4 v ∧ pderiv 3 p ∉ pointKer4 v

theorem certified_count {k : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (hl : lo ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ hi)
    (src : ∀ u ∈ s :: ss, proved lo hi u)
    (hcert : certified x h D a₀ k s ss)
    (hp : Irreducible p) (hc : HasCap4 p x) (hx : Chamber4 x.1)
    (he : 0 < p.degreeOf 2) (hz : 0 < p.degreeOf 3) (haa : a₀ ≤ p.degreeOf 3)
    (hs : Δ ⊆ Γ) (hr : ∀ γ ∈ Δ, Regular p (jetPoint M F γ)) :
    Δ.card ≤ k := by
  obtain ⟨hsmall,hD,hD',hcross,hg,hk⟩ := hcert
  have b := starting hp hc he hz hx hsmall
  have r := agrees_route b he haa
    (fun u hu => collectDevice (F:=F) hlo hhi hl hh (src u hu)) hg
  have hp' : Hits M F Δ p := fun γ hγ => (hr γ hγ).1
  have hq : Hits M F Δ (imageP p) :=
    fun γ hγ => (image_eval M F (hs hγ) p).mpr (hp' γ hγ)
  have hh' := r.total b hlo (by omega) hD hD' hcross hs (Finset.Subset.refl Γ) hp' hq (by
    intro γ hγ S hm hon hfree
    have hps : p ∈ S := hm.le (Ideal.subset_span (by simp))
    have hqs : imageP p ∈ S := hm.le (Ideal.subset_span (by simp))
    exact ⟨hfree,clean_branch M F (hs hγ) hp hc hz hsmall hm.isPrime hps hqs hon
      (hr γ hγ).2.1 (hr γ hγ).2.2⟩)
  omega


end
end Koala7049.Lift
