import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound

set_option Elab.async false

namespace Koala6977.Low.Mark
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound

structure Params where
  w : Nat
  bl : Nat
  jl : Nat
  tl : Nat
  bh : Nat
  jh : Nat
  th : Nat
  mu : Nat
  wb : Nat
  wj : Nat
  wt : Nat
deriving Inhabited

def markBox (p : Params) := g0Box p.bh p.jh p.th
def price (p : Params) (b j t : Nat) := p.wb*max b j + p.wj*j + p.wt*t
def weightsOK (p : Params) : Bool :=
  let s := markBox p
  let w := baLinWeights (mkBAGram s) s.b s.j s.t
  w.1 ≤ 480*p.wb && w.2.1 ≤ 480*p.wj && w.2.2 ≤ 480*p.wt

structure Applicable {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) : Prop where
  lowerB : p.bl ≤ (shape4 ctx.g0).b
  lowerJ : p.jl ≤ (shape4 ctx.g0).j
  lowerT : p.tl ≤ (shape4 ctx.g0).t
  upperB : (shape4 ctx.g0).b ≤ p.bh
  upperJ : (shape4 ctx.g0).j ≤ p.jh
  upperT : (shape4 ctx.g0).t ≤ p.th
  minW : p.w ≤ ctx.CW
  mass : p.mu*CAP_UNIT ≤ ctx.M
  weights : weightsOK p = true

def rejects (p : Params) (b j t : Nat) : Bool :=
  b+5*j+9*t < p.w || ((b<p.bl || j<p.jl || t<p.tl) && price p b j t < 4*p.mu*CAP_UNIT)

theorem price_mono (p : Params) {b j t b' j' t' : Nat} (hb : b≤b') (hj : j≤j') (ht : t≤t') :
    price p b j t ≤ price p b' j' t' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hb hj)) (Nat.mul_le_mul_left _ hj)) (Nat.mul_le_mul_left _ ht)
private theorem evalBALin_wG0_eq {g0 p : Shape}
    (hb : g0.j ≤ g0.b) (ht : 1 ≤ g0.t) (hj : 3 * g0.t + 3 ≤ g0.j) (hp3t : 3 * p.t ≤ p.j) :
    B_A g0 (chShape p) g0 =
      evalBALin (baLinWeights (mkBAGram g0) g0.b g0.j g0.t) p.b p.j p.t := by
  have hcl : (⟨max g0.b g0.j, g0.j, min g0.t (g0.j / 3)⟩ : Shape) = g0 := by
    cases g0 with | mk b j t => dsimp only at hb ht hj ⊢; simp only [Shape.mk.injEq]; exact ⟨max_eq_left hb, trivial, min_eq_left (by omega)⟩
  rw [evalBALin_eq_B_A hb ht hj hp3t, hcl]

private theorem isRelPrime_of_irreducible_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p f : R} (hp : Irreducible p) (hndiv : ¬ (p ∣ f)) : IsRelPrime p f := by
  intro d hdp hdf
  obtain ⟨c, hc⟩ := hdp
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso
    obtain ⟨u, rfl⟩ := hcu
    have hpd : p ∣ d := ⟨(u⁻¹ : Rˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hndiv (hpd.trans hdf)

theorem coprime_charge {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p)
    (f : MvPolynomial (Fin 4) k) (hf : f ≠ 0)
    (hc : ¬ ctx.g0 ∣ f) : 4*(∑ i ∈ ctx.T, ctx.vP i f*ctx.w i) ≤ price p (shape4 f).b (shape4 f).j (shape4 f).t := by
  let box := markBox p
  have ch := g0Box_chamber (b_hi:=p.bh) (j_hi:=p.jh) (t_hi:=p.th) (ctx.hg0_t_pos.trans ha.upperT)
  have hin : InBox (shape4 ctx.g0) box := inBox_g0Box ha.upperB ha.upperJ ha.upperT
  have hpoly := ctx.bent_bound box ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hin
    ch.1 ch.2.1 ch.2.2 ctx.g0 f ctx.hg0_irred.ne_zero hf (isRelPrime_of_irreducible_not_dvd ctx.hg0_irred hc)
  have hM : (∑ i ∈ ctx.T,ctx.vP i f*ctx.w i) ≤ ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i f * ctx.w i := by
    apply sum_le_sum
    intro i hi
    have h1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
    simpa only [one_mul] using Nat.mul_le_mul_right (ctx.w i) (Nat.mul_le_mul_right (ctx.vP i f) h1)
  have hc0 : InBox (chShape (shape4 ctx.g0)) box :=
    ⟨max_le (ha.upperB.trans (le_max_left _ _)) (ha.upperJ.trans ((le_max_left _ _).trans (le_max_right _ _))),
     ha.upperJ.trans (le_max_left _ _),ha.upperT⟩
  have hbb : B_A box (chShape (shape4 ctx.g0)) (chShape (shape4 f)) ≤
      B_A box (chShape (shape4 f)) box := by
    rw [B_A_symm]
    exact B_A_mono_right ch.1 ch.2.1 ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hc0
  rw [evalBALin_wG0_eq (g0:=box) ch.1 ch.2.1 ch.2.2 (shape4_three_t_le_j f)] at hbb
  have hw := ha.weights
  simp only [weightsOK,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hs : evalBALin (baLinWeights (mkBAGram box) box.b box.j box.t) (shape4 f).b (shape4 f).j (shape4 f).t ≤
      480 * price p (shape4 f).b (shape4 f).j (shape4 f).t := by
    unfold evalBALin price
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hw.1.1) (Nat.mul_le_mul_right _ hw.1.2))
      (Nat.mul_le_mul_right _ hw.2)
  have hh := (Nat.mul_le_mul_left 1920 hM).trans (hpoly.trans (hbb.trans hs))
  omega

theorem coprime_mass {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p)
    (f : MvPolynomial (Fin 4) k) (hf : f ≠ 0) (hm : ∀ i ∈ ctx.T, f ∈ ctx.P i)
    (hc : ¬ ctx.g0 ∣ f) : 4*p.mu*CAP_UNIT ≤ price p (shape4 f).b (shape4 f).j (shape4 f).t := by
  have h : ctx.M ≤ ∑ i ∈ ctx.T,ctx.vP i f*ctx.w i := by
    apply sum_le_sum
    intro i hi
    simpa only [one_mul] using Nat.mul_le_mul_right (ctx.w i) (ctx.vP_pos_of_mem i hi f (hm i hi) hf)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 4 (ha.mass.trans h)).trans (coprime_charge ctx p ha f hf hc)

theorem reject_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p)
    {b j t : Nat} (hr : rejects p b j t = true)
    (f : MvPolynomial (Fin 4) k) (hf : f ≠ 0) (hm : ∀ i ∈ ctx.T, f ∈ ctx.P i)
    (hb : (shape4 f).b ≤ b) (hj : (shape4 f).j ≤ j) (ht : (shape4 f).t ≤ t) : False := by
  simp only [rejects,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hr
  rcases hr with hw | ⟨hbelow,hcost⟩
  · have h := ha.minW.trans (ctx.hg0_min f hf hm)
    unfold linWeight at h; omega
  · have hnd : ¬ ctx.g0 ∣ f := by
      rintro ⟨q,hq⟩
      have hn : q ≠ 0 := fun h => hf (by simp [hq,h])
      have hs := shape4_mul_eq ctx.hg0_irred.ne_zero hn
      rw [← hq] at hs
      have := ha.lowerB
      have := ha.lowerJ
      have := ha.lowerT
      rcases hs with ⟨_,_,_⟩
      rcases hbelow with (h|h)|h <;> omega
    exact hcost.not_ge ((coprime_mass ctx p ha f hf hm hnd).trans (price_mono p hb hj ht))

end Koala6977.Low.Mark
