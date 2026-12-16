import ProximityPrize.SubmissionLower.Tile88

/-! Advance one order at a time. Every column j has its own coarsest
certified subinterval of orders, retaining all exact integer constraints. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

structure Band where
  stop:ℕ
  plan:Tiles

def checkedBands (j:ℕ):ℕ → List Band → Bool
 | u,[] => decide (398≤u)
 | u,B::bs =>
   decide (u≤B.stop ∧ B.stop<398 ∧ norm89 u=norm89 B.stop) &&
   (decide (13920/(430-B.stop)<j) ||
      coverCheck88 u B.stop j (max ((j+2)/3) (norm89 u-5*j)) (32160/(430-B.stop)) 0 (j/3) B.plan) &&
   checkedBands j (B.stop+1) bs

def Eligible88 (j u:ℕ):Prop :=
  ∀ (w:Word) (Γ:Finset K) (s:Scalar) (hm:Messages6979 w Γ s)
    (D:Retained hm) (J:Columns) (cap:ℕ) (_:D.Pressure J cap)
    (i:ℕ),u ≤ i → i<398 → D.AllOpen88 J i →
    ∀ f:GenJets, Irreducible f → (shape4 f).b<K1.p → norm89 i ≤ weight f →
      j=(shape4 f).j → (∀ W∈layer D.data J (i+1),f∣W) → D.paid.card≤cap

theorem Pressure.common_bounds {cap stop:ℕ} (P:D.Pressure J cap) {f:GenJets}
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hstop:stop<398)
    (common:∀ W∈layer D.data J (stop+1),f∣W):
    (shape4 f).b≤32160/(430-stop) ∧ (shape4 f).j≤13920/(430-stop):=by
  obtain ⟨V,hV,hn⟩:=has450_86 D.data P.src.count
    (fun i hi=>P.layerWide i (by omega)) P.src.supply
  have hd:=forced_power D.data P.src.down P.src.box hf hp common 430 V hV
  rw [show 430+1-(stop+1)=430-stop by omega] at hd
  have box:=Proof05.box_trans (Proof05.box_dvd hn hd)
    (mem_box4Submodule_iff.mp (layer_box D.data P.src.box 430 hV) : InBox (shape4 V) bank)
  have he:=powered88 hf.ne_zero (430-stop)
  simp only [InBox,bank,he.1,he.2.1] at box
  exact ⟨(Nat.le_div_iff_mul_le (by omega:0<430-stop)).mpr ((Nat.mul_comm _ _).trans_le box.1),
    (Nat.le_div_iff_mul_le (by omega:0<430-stop)).mpr ((Nat.mul_comm _ _).trans_le box.2.1)⟩


theorem bands_ok88 {j u:ℕ} (bands:List Band) (h:checkedBands j u bands=true):Eligible88 j u:=by
  induction bands generalizing u with
  | nil =>
    rw [checkedBands] at h
    have := of_decide_eq_true h
    intro w Γ s hm D J cap P i lo hi
    omega
  | cons B bands ih =>
    rw [checkedBands] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hs,ok⟩,later⟩:=h
    have hu:=of_decide_eq_true hs
    intro w Γ s hm D J cap P i lo hi all f hf hp hw hj common
    by_cases test:i≤B.stop
    · have hcommon:∀ W∈layer D.data J (B.stop+1),f∣W:=by
        intro W hW
        exact common W (layer_anti D.data J (show i+1≤B.stop+1 by omega) hW)
      have nm:norm89 u=norm89 i:=le_antisymm (norm_anti lo) ((norm_anti test).trans_eq hu.2.2.symm)
      have openU:D.AllOpen88 J u:=by
        unfold AllOpen88
        rw [nm]
        refine ⟨?_,all.2⟩
        intro g hg gp gw
        obtain ⟨Q,hQ,hdiv⟩:=all.1 g hg gp gw
        exact ⟨Q,layer_anti D.data J lo hQ,hdiv⟩
      have hb:=P.common_bounds hf hp hu.2.1 hcommon
      rw [←nm] at hw
      rw [hj] at ok
      rcases Bool.or_eq_true_iff.mp ok with z|good
      · have:=of_decide_eq_true z;omega
      have ha:=jbound86 f
      have ht:=(index_range f).2
      change norm89 u≤(shape4 f).b +5*(shape4 f).j at hw
      exact P.covered openU hf hp hw hcommon (by omega) hb.1 (Nat.zero_le _)
        (by omega) good
    exact ih (u:=B.stop+1) later w Γ s hm D J cap P i (by omega) hi all f hf hp hw hj common

def Verified88 (a b:ℕ):Prop:=∀ j,a≤j → j<b → Eligible88 j 273

theorem Verified88.join {a b c:ℕ} (A:Verified88 a b) (B:Verified88 b c):Verified88 a c:=by
  intro j hj hk
  rcases Nat.lt_or_ge j b with h|h
  · exact A _ hj h
  exact B _ h hk

theorem Verified88.next {a:ℕ} (A:Eligible88 a 273):Verified88 a (a+1):=by
  intro j hj hk
  rwa [show j=a by omega]

theorem Pressure.reach {cap:ℕ} (P:D.Pressure J cap) (bad:¬D.paid.card≤cap)
    (ready:Verified88 0 422):D.AllOpen88 J 398:=by
  have start:D.AllOpen88 J 273:=by
    constructor
    · intro f hf hp hw
      exact escape_large_factor D.data (box_volume GenericField) P.src.down P.src.box P.src.count
        (by unfold Certified;decide:Certified 335 273 382)
        (fun i hi=>P.layerWide i (by omega)) P.src.supply hf hp hw
    · intro W hn hb q hq hd hw
      have small:=P.small W hn hb
      exact ⟨(small.1 q hq hd hw).trans (min_le_left _ _),small.2 q hq hd hw⟩
  suffices hi:∀ i,273 ≤ i → i≤398 → D.AllOpen88 J i from hi 398 (by decide) le_rfl
  intro i low endp
  induction i,low using Nat.le_induction with
  | base => exact start
  | succ i low ih =>
    have prev:=ih (by omega)
    constructor
    · intro f hf hp hw
      by_contra! comm
      have z:=(P.common_bounds hf hp (by omega:i<398) comm).2
      have t:13920/(430-i) ≤ 13920/33:=Nat.div_le_div_left (by omega) (by omega)
      have h:=(ready (shape4 f).j (Nat.zero_le _) (by omega))
      exact bad (h w Γ s hm D J cap P i low (by omega) prev f hf hp ((norm_succ i).trans hw) rfl comm)
    · intro W hn hb q hq hd hw
      rcases lt_or_ge (weight q) (norm89 i) with h|h
      · exact prev.2 W hn hb q hq hd h
      have hp:=((Proof05.box_dvd hn hd).1.trans hb.1).trans_lt (by decide:bank.b<K1.p)
      exact climb93 P.src prev hq hp h hw

theorem ignore93 {a b j:ℕ} (h:a<b ∧ b≤398 ∧ 13920/(430-(b-1))<j)
    (tail:Eligible88 j b):Eligible88 j a:=by
  intro w Γ s hm D J cap P i lo hi all f hf hp hw hj common
  by_cases seg:b ≤ i
  · exact tail w Γ s hm D J cap P i seg hi all f hf hp hw hj common
  have t:13920/(430-i) ≤ 13920/(430-(b-1)):=Nat.div_le_div_left (by omega) (by omega)
  have z:=(P.common_bounds hf hp hi common).2
  omega
theorem stop93 (j:ℕ):Eligible88 j 398:=by
  intro w Γ s hm D J cap P i lo hi
  omega

end Retained
end
end Koala6979.Proof07
