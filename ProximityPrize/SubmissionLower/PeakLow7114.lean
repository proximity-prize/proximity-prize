import ProximityPrize.SubmissionLower.Paid
import ProximityPrize.SubmissionLower.Gate7101
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Tests
open Layers
def taxBox7 : Trial := ⟨1500,27,10,73,[6,3,1]⟩
def taxBox7H : List (List Window) := [r103 2 0x8202380a15c56304b023de42200486cb7914a600f07807,r103 1 0x220076b65ced58c00788f04,r103 1 0x2080a87e25e458c00a58f02,r103 1 0x2080ceec7ec358c00e78f02,r103 1 0x2080f631fc1c58c01298f03,r103 1 0x20811e7c577b58c016b8f03,r103 1 0x208147f5254758c01ad8f03,r103 1 0x208172c2a38758c01ef8f04,r103 1 0x20819f080b3d58c02318f04,r103 1 0x2081cce5b89458c02738f04,r103 1 0x2081fc79471e58c02b58f05,r103 1 0x2083bce80f5158c02f78f05,r103 1 0x20846810387258c03398f05,r103 1 0x2084c1fb7f0258c037b8f06,r103 1 0x20851e3cac2f58c03bd8f06,r103 1 0x20857cedc9ea58c03ff8f06,r103 1 0x2085de27093358c04418f07,r103 1 0x208641fed20858c04838f07,r103 1 0x2086a889d4c358c04c58f07,r103 1 0x208711db1c8058c05078f08,r103 1 0x20877e04225958c05498f08,r103 1 0x2087ed14e11958c058b8f08,r103 1 0x20885f1be92f58c05cd8f09,r103 1 0x2088d426749658c060f8f09,r103 1 0x20894c407a8358c06518f09,r103 1 0x2089c774c2a858c06938f0a,r103 1 0x220a45ccf7eb58c06d58f0a,r103 1 0x208b8bb72a4f58c07178f0a,r103 1 0x220c17d07dcc58c07598f0b,r103 1 0x220ca73aae0458c079b8f0b,r103 1 0x220d39fc6c6758c07dd8f0b,r103 1 0x220dd01b95ee58c081f8f0c,r103 1 0x220e699d40e258c08618f0c,r103 1 0x220f0685c9da58c08a38f0c,r103 1 0x220fa6d8dffd58c08e58f0d,r103 1 0x22104a99907a58c09278f0d,r103 1 0x2210f1ca514f58c09698f0d,r103 1 0x22119c6d0b5658c09ab8f0e,r103 1 0x22124a8323a858c09ed8f0e,r103 1 0x2212fc0d845658c0a2f8f0e,r103 1 0x2213b10ca48e58c0a718f0f,r103 1 0x22146980901e58c0ab38f0f,r103 1 0x22152568ee7c58c0af58f0f,r103 1 0x2215e4c5093a58c0b378f10,r103 1 0x2216a793d20b58c0b798f10,r103 1 0x22176dd3e84f58c0bbb8f10,r103 1 0x221837839e3658c0bfd8f11,r103 1 0x221904a0fd7b58c0c3f8f11,r103 1 0x221aa19394ef58c0c818f11,r103 1 0x221b7abe711f58c0cc38f12,r103 1 0x221c575ffc1958c0d058f12,r103 1 0x221d37755a0258c0d478f12,r103 1 0x221e1afb767858c0d898f13,r103 1 0x221f01ef07a258c0dcb8f13,r103 1 0x221fec4c910358c0e0d8f13,r103 1 0x2220da10661558c0e4f8f14]
def taxBox7F : List (List Window) := [r103 1 0x7001,r103 1 0x7002,r103 1 0x7002,r103 1 0x7002,r103 1 0x7003,r103 1 0x7003,r103 1 0x7003,r103 1 0x7004,r103 1 0x7004,r103 1 0x7004,r103 1 0x7005,r103 1 0x7005,r103 1 0x7005,r103 1 0x7006,r103 1 0x7006,r103 1 0x7006,r103 1 0x7007,r103 1 0x7007,r103 1 0x7007,r103 1 0x7008,r103 1 0x7008,r103 1 0x7008,r103 1 0x7009,r103 1 0x7009,r103 1 0x7009,r103 1 0x700a,r103 1 0x700a,r103 1 0x700a,r103 1 0x2086d8d60db84560759700b,r103 1 0x208727137a1e456079b700b,r103 1 0x208776f7fe0645607dd700b,r103 1 0x2087c8864508456081f700c,r103 1 0x20881bc08e234560861700c,r103 1 0x208870a8b1d045608a3700c,r103 1 0x2088c74027ce45608e5700d,r103 1 0x20891f880c9f4560927700d,r103 1 0x2089798126b44560969700d,r103 1 0x2089d52beb5645609ab700e,r103 1 0x208a3288833d45609ed700e,r103 1 0x208a9196cee44560a2f700e,r103 1 0x208af2566a984560a71700f,r103 1 0x208b54c6b2424560ab3700f,r103 1 0x208bb8e6c4f44560af5700f,r103 1 0x208c1eb5883b4560b377010,r103 1 0x208c8631ab304560b797010,r103 1 0x208cef59a95d4560bbb7010,r103 1 0x208d5a2bcd694560bfd7011]
theorem taxBox7Valid : Taxed taxBox7 143 58 := taxTest.sound (M:=taxBox7H) (N:=taxBox7F) (by decide +kernel)
end Aster71.Tests
end
section
set_option linter.all false
set_option Elab.async false
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace105 [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+1007) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end BevelChordProof
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def InnerBelow (m : ℕ) : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), D.natDegree ≤ m ∧ Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132078 ∧
    First fam (sitesK fam) R H ∧ ShortPick fam (sitesK fam) R H ∧
    5 ≤ Raw.index H ∧ Raw.index H ≤ 12 ∧ wideGarden H.totalDegree (Raw.index H)

private theorem taxBox7_small {e v : ℕ} (h : possible taxBox7 e v) :
    graphI e v (taxBox7.price v) true :=
  of_decide_eq_true (limits_sound
    (by decide +kernel : limits taxBox7 (fun e v => decide (graphI e v (taxBox7.price v) true)) = true) h)

private theorem reject_boostedBox {k E : Type} [Field k] [Field E]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
    {ρ : K →+* k} {f : Family} {R H : Form k}
    (src : Source ρ f R E) (fit : Fits f 132078)
    (rich : Rich f (fieldJet E ρ f) R H (primary.price (Raw.index H)))
    (hb : boostedBox H.totalDegree (Raw.index H)) : False := by
  have inlet : Inlet ρ f R E := ⟨src.seed, fit, src.table⟩
  obtain ⟨q⟩ := src.table
  rcases hb with ⟨hu7, hb25⟩ | ⟨hu12, hlo8, hhi11⟩
  · have hrich66 : Rich f (fieldJet E ρ f) R H 66000000000000000 := by
      refine ⟨rich.toAtom, rich.full, lt_of_not_ge fun hn₀ => ?_⟩
      have htw : TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 145 61 := by
        rw [hu7, hb25]; exact Biv.twin_7_25
      obtain ⟨F, hF, hbF, huF⟩ := htw.seed src rich fit
      have hnF := right_ne_zero_of_mul hF.ne
      have hx : (H*F).totalDegree ≤ 145 + H.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right hbF _
      have hy : Raw.index (H*F) ≤ 61 + Raw.index H := by
        rw [index_mul rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right huF _
      have h' : Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)) :=
        ⟨⟨rich.prime, dvd_mul_right .., rich.positive⟩, rich.full, rich.large⟩
      have hre : boxTry7.r ≤ H.totalDegree := by rw [hb25]; decide
      have hte : boxTry7.t ≤ Raw.index H := by rw [hu7]; decide
      have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) boxTry7.z := by
        rw [hu7, hb25]; decide +kernel
      have hbd : 66000000000000000 + 251 + boxTry7.price 61 < target := by decide +kernel
      obtain ⟨G, hG⟩ := hF.retry_cap (W:=boxTry7) q.toSetup h'.divides hy
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
      obtain ⟨hg, hk⟩ := hG.focus q hF PassboxTry7.valid (h'.reserve q.toSetup hre hte hah.sound)
      by_cases hgr0 : graphI G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) true
      · exact hg.reject q hF (graph_sound hgr0)
      have hposG := hg.possible hF hk
      have hsmall := box_small_7 hposG
      have hG_info : (Raw.index G = 3 ∧ 10 ≤ G.totalDegree ∧ G.totalDegree ≤ 14) ∨
          (Raw.index G = 4 ∧ 5 ≤ G.totalDegree ∧ G.totalDegree ≤ 10) ∨
          (Raw.index G = 5 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 5 ∧
            graphI G.totalDegree 5 35200000000000000 true) := by
        rcases hsmall with hgr | ⟨hv4, he14⟩ | h5
        · exact (hgr0 hgr).elim
        · have hv3 := hg.full.low
          have hpos_lim := hposG.2.2.2
          have hpos_lo := hposG.2.2.1
          generalize G.totalDegree = e at hgr0 hv4 he14 hpos_lim hpos_lo ⊢
          generalize Raw.index G = v at hgr0 hv4 hv3 hpos_lim hpos_lo ⊢
          interval_cases v
          · have : 1 ≤ e := by omega
            by_contra! hc
            have : e ≤ 9 := by omega
            interval_cases e <;> exact hgr0 (by decide +kernel)
          · have hlim4 : boxTry7.limit 4 = 10 := by decide +kernel
            rw [hlim4] at hpos_lim
            have : 2 ≤ e := by omega
            by_contra! hc
            have : e ≤ 4 := by omega
            interval_cases e <;> exact hgr0 (by decide +kernel)
        · exact Or.inr (Or.inr h5)
      have hG_card : (hits f (fieldJet E ρ f) G).card ≤ 50859275431351200 := by
        rcases hG_info with ⟨hv, _, he⟩ | ⟨hv, _, he⟩ | ⟨hv, _, _, hgr5⟩
        · have h1 := Inlet.early_bound40 ⟨hF, fit, src.table⟩ hg (by omega) (by omega)
          rw [hv] at h1; exact h1.trans (by decide +kernel)
        · have h1 := Inlet.early_bound40 ⟨hF, fit, src.table⟩ hg (by omega) (by omega)
          rw [hv] at h1; exact h1.trans (by decide +kernel)
        · have h1 := hg.graph q hF (graph_sound (by rwa [hv])) (fun _ => rfl)
          exact h1.trans (by decide +kernel)
      have hd1 : taxBox7.r ≤ H.totalDegree + G.totalDegree := by
        rcases hG_info with ⟨_, hl, _⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _, _⟩ <;> rw [hb25] <;> change 27 ≤ _ <;> omega
      have hd2 : taxBox7.t ≤ Raw.index H + Raw.index G := by
        rcases hG_info with ⟨hv, _, _⟩ | ⟨hv, _, _⟩ | ⟨hv, _, _, _⟩ <;> rw [hu7, hv] <;> decide
      have hf1 : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) taxBox7.z := by
        rw [hu7, hb25]; decide +kernel
      have hf2 : Ahead G.totalDegree (Raw.index G) (boxTry7.price (Raw.index G)) taxBox7.z := by
        rcases hG_info with ⟨hv, hl, hr⟩ | ⟨hv, hl, hr⟩ | ⟨hv, hl, hr, _⟩ <;>
          (rw [hv]; generalize G.totalDegree = e at hl hr ⊢; interval_cases e <;> decide +kernel)
      have hp : Reserve f (fieldJet E ρ f) (H*F) (H*G) taxBox7 :=
        hG.reserve q.toSetup h' hg hd1 hd2 hf1.sound hf2.sound
      have hu' : Raw.index (H*F) ≤ 61 - Raw.index G + Raw.index (H*G) := by
        rw [index_mul rich.prime.ne_zero hg.prime.ne_zero]
        have : Raw.index G ≤ 5 := by rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩ <;> omega
        omega
      have hc : (hits f (fieldJet E ρ f) (H*G)).card + 251 + taxBox7.price (61 - Raw.index G) < target := by
        rw [hits, locus_mul]
        have hsum := (Finset.card_union_le (hits f (fieldJet E ρ f) H) (hits f (fieldJet E ρ f) G)).trans
          (Nat.add_le_add hn₀ hG_card)
        unfold hits at hsum
        have hpr : taxBox7.price (61 - Raw.index G) ≤ 87000000000000000 := by
          rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩ <;> rw [hv] <;> decide +kernel
        unfold target; omega
      obtain ⟨Q, hQ⟩ := hF.retry_cap (W:=taxBox7) q.toSetup hG.joint hu' hc
      obtain ⟨hq, hq'⟩ := hQ.focus_tax q hF taxBox7Valid (by decide) (by decide)
        (by
          rw [limitA, if_neg (by decide : ¬143 = 0),
              MvPolynomial.totalDegree_mul_of_isDomain rich.prime.ne_zero hg.prime.ne_zero]
          have : 2 ≤ G.totalDegree := by rcases hG_info with ⟨_,hl,_⟩|⟨_,hl,_⟩|⟨_,hl,_,_⟩ <;> omega
          omega)
        (by
          rw [limitU, if_neg (by decide : ¬58 = 0), index_mul rich.prime.ne_zero hg.prime.ne_zero]
          have : 3 ≤ Raw.index G := hg.full.low
          omega)
        hp
      exact hq.reject q hF (graph_sound (taxBox7_small (hq.possible hF hq')))
    exact inlet.grid_reject hrich66 (by rw [hu7, hb25]; exact Biv.box7_25_hi) le_rfl fit
  · have hrich145 : Rich f (fieldJet E ρ f) R H 145000000000000000 := by
      refine ⟨rich.toAtom, rich.full, lt_of_not_ge fun hn₀ => ?_⟩
      have htw : TwinPlan H.totalDegree (Raw.index H) (primary.price (Raw.index H)) 151 63 := by
        rw [hu12]
        generalize H.totalDegree = b at hlo8 hhi11 ⊢
        interval_cases b
        · exact Biv.twin_12_8
        · exact Biv.twin_12_9
        · exact Biv.twin_12_10
        · exact Biv.twin_12_11
      obtain ⟨F, hF, _, huF⟩ := htw.seed src rich fit
      have hnF := right_ne_zero_of_mul hF.ne
      have hy : Raw.index (H*F) ≤ 63 + Raw.index H := by
        rw [index_mul rich.prime.ne_zero hnF, add_comm]
        exact Nat.add_le_add_right huF _
      have h' : Rich f (fieldJet E ρ f) (H*F) H (primary.price (Raw.index H)) :=
        ⟨⟨rich.prime, dvd_mul_right .., rich.positive⟩, rich.full, rich.large⟩
      have hre : boxTry12.r ≤ H.totalDegree := by change 8 ≤ _; omega
      have hte : boxTry12.t ≤ Raw.index H := by rw [hu12]; decide
      have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) boxTry12.z := by
        rw [hu12]; generalize H.totalDegree = b at hlo8 hhi11 ⊢; interval_cases b <;> decide +kernel
      have hbd : 145000000000000000 + 251 + boxTry12.price 63 < target := by decide +kernel
      obtain ⟨G, hG⟩ := hF.retry_cap (W:=boxTry12) q.toSetup h'.divides hy
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
      obtain ⟨hg, hk⟩ := hG.focus q hF PassboxTry12.valid (h'.reserve q.toSetup hre hte hah.sound)
      exact hg.reject q hF (graph_sound (box_small_12 (hg.possible hF hk)))
    have hcert : GridCertificate 132078 H.totalDegree (Raw.index H) 145000000000000000 := by
      rw [hu12]
      generalize H.totalDegree = b at hlo8 hhi11 ⊢
      interval_cases b
      · exact Biv.box12_8_hi
      · exact Biv.box12_9_hi
      · exact Biv.box12_10_hi
      · exact Biv.box12_11_hi
    exact inlet.grid_reject hrich145 hcert le_rfl fit

theorem lowBelow {m : ℕ} (hm₀ : m ≤ 1007) (move : LightTransfer embedK extK)
    (inside : ¬ InnerBelow m) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 m := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132078 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace105 (fam:=fam) ρ h lo (by omega)
  have hs : Fits fam 132078 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨R,src,hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ move
  let f := fam
  have fit := hs
  have τ' := τ
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_max q hit
  rcases routes cap high with hg|hg|hg|hg
  · have hlo : 5 ≤ Raw.index H := by
      by_cases h5 : 5 ≤ Raw.index H
      · exact h5
      exfalso
      have hdegH : H.totalDegree ≤ 17 := by unfold garden at hg; omega
      have h5' := Inlet.beyond_four src fit rich pick (fun {S₀ Q} hS₀ hQ h5Q h12Q hlimQ => by
        have safeQ := of_decide_eq_true (limits_sound entryGuard (hQ.possible (W:=broad) hS₀ hlimQ))
        have hQR : Excess f (fieldJet E ρ f) R 1 Q primary :=
          (show Excess f (fieldJet E ρ f) S₀ 1 Q primary from
            ⟨hQ.toAtom, by simpa using hQ.divides, by rw [sites_one]; exact hQ.large⟩).return_to
            src.seed (one_dvd _) q.toSetup hQ safeQ
        exact hQ.large.not_ge (pick.1 Q hQR.toAtom ⟨h12Q, hlimQ⟩ (by unfold priority; omega))) hg
      omega
    have hh : First f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    exact inside ⟨f,D,_,R,H,by omega,τ',src,fit,hh,pick,hlo,high,reduce_pairs hg hlo⟩
  · exact rich.reject q src.seed (graph_sound hg)
  · exact inlet.grid_reject rich hg le_rfl fit
  · exact reject_boostedBox src fit rich hg

def PrimeExclusion : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R G : Form baseK},
    Swell.Trace embedK f D S → Inlet embedK f R extK → PrimeCase f (sitesK f) R G → False

abbrev Transfer := LightTransfer embedK extK

def PrimeBelow (m : ℕ) : Prop :=
  ∀ {f : Family} {D : Polynomial baseK} {S : Banner.Axis baseK} {R G : Form baseK},
    D.natDegree ≤ m → Swell.Trace embedK f D S → Inlet embedK f R extK →
      PrimeCase f (sitesK f) R G → False

theorem lowerBelow {m : ℕ} (hm₀ : m ≤ 1007) (move : Transfer) (close : PrimeBelow m) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 m := by
  apply lowBelow hm₀ move
  rintro ⟨f,D,S,R,H,hd,τ,src,fit,first,pick,lo,hi,hg⟩
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨G,hh⟩ := settle src fit τ first pick hg
  have g : Inlet embedK f R extK := ⟨src.seed,fit,src.table⟩
  exact close hd τ g hh

theorem lower (move : Transfer) (close : PrimeExclusion) :
    GoalPacket7101.ExcludeAt 250220000000000000 1 1007 :=
  lowerBelow le_rfl move (fun _ τ g hh => close τ g hh)

end Peak7114Low
end
