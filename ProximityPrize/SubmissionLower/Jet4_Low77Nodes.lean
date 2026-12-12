import ProximityPrize.SubmissionLower.Jet4_Low77Breakpoints
import ProximityPrize.SubmissionLower.Jet4_Low77Spec

set_option Elab.async false

namespace Koala6977.Low.Primary
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_Alpha
open Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_V4 Koala6978.Jet4.Subcase2bTables24k
open Koala6977.Low.Mark Koala6977.Low.Cover
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

def tileBox (t : TileCert) : Bounds := ⟨t.b_lo,t.j_lo,t.t_lo,t.b_hi,t.j_hi,t.t_hi⟩
def paramsBox (p : Params) : Bounds := ⟨p.bl,p.jl,p.tl,p.bh,p.jh,p.th⟩
def insideBox (small large : Bounds) : Bool :=
  large.bl≤small.bl && large.jl≤small.jl && large.tl≤small.tl &&
    small.bh≤large.bh && small.jh≤large.jh && small.th≤large.th

theorem fits_larger {s l : Bounds} {b j t : Nat} (h : insideBox s l=true) (f : Cover.Fits s b j t) :
    Cover.Fits l b j t := by
  simp only [insideBox,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Cover.Fits at *;omega

def shapeW (s : Bounds) := s.bl+5*s.jl+9*s.tl
def FitsG {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι) (s : Bounds) :=
  Cover.Fits s (shape4 ctx.g0).b (shape4 ctx.g0).j (shape4 ctx.g0).t

theorem shapeW_le {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] {ctx : Subcase2bCtx k ι}
    {s : Bounds} (f : FitsG ctx s) : shapeW s ≤ ctx.CW := by
  unfold FitsG Cover.Fits at f;unfold shapeW Subcase2bCtx.CW linWeight;omega

def paramsOK (p : Params) : Bool :=
  p.w≤shapeW (paramsBox p) && 1≤p.bl && 1≤p.jl && 1≤p.tl && 1≤p.w &&
    capW8000 p.w == p.mu && decide (Alpha.weightActual p = Alpha.weightTuple p)

structure ParamFacts {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) : Prop where
  use : Applicable ctx p
  weights : Alpha.weightActual p = Alpha.weightTuple p
  count : capW8000 p.w = p.mu
  posB : 1≤p.bl
  posJ : 1≤p.jl
  posT : 1≤p.tl
  posW : 1≤p.w

theorem params_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)
    {p : Params} (ok : paramsOK p=true) (fits : FitsG ctx (paramsBox p))
    (hmass : capW8000 ctx.CW*CAP_UNIT≤ctx.M) : ParamFacts ctx p := by
  simp only [paramsOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hw,hb⟩,hj⟩,ht⟩,hw'⟩,hmu⟩,hcost⟩ := ok
  have hle := hw.trans (shapeW_le fits)
  have hmass' := (Nat.mul_le_mul_right CAP_UNIT (capW8000_mono hle)).trans hmass
  rcases fits with ⟨b0,b1,j0,j1,t0,t1⟩
  refine ⟨⟨b0,j0,t0,b1,j1,t1,hle,hmu ▸ hmass',?_⟩,hcost,hmu,hb,hj,ht,hw'⟩
  unfold weightsOK
  change (decide ((Alpha.weightActual p).1 ≤ _) && decide ((Alpha.weightActual p).2.1 ≤ _) && decide ((Alpha.weightActual p).2.2 ≤ _))=true
  simp [hcost,Alpha.weightTuple]

theorem root_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)
    (bent : Bent ctx) (hmass : capW8000 ctx.CW*CAP_UNIT≤ctx.M)
    (t : TileCert) (checked : checkTileWrap24k t=true) (fits : FitsG ctx (tileBox t)) :
    Alpha.Rates ctx t.ex_num t.alpha_N ∧
    (t.isTypeA=false → ∀ bp ∈ t.bps.toList, rank ctx bp.1 ≤ bp.2.1) := by
  have hW : min (shapeW (tileBox t)) W_CAP_EFF_MAX ≤ ctx.CW := (min_le_left _ _).trans (shapeW_le fits)
  have hM := (Nat.mul_le_mul_right CAP_UNIT (min_le_left (capW8000 ctx.CW) CAP_W24K_MAX)).trans hmass
  simp only [checkTileWrap24k,Bool.and_eq_true,Nat.ble_eq] at checked
  obtain ⟨⟨⟨hb,hj⟩,hw⟩,hc⟩ := checked
  have own := globalOwnW24k_valid ctx bent hw hW ((min_le_right _ _).trans (by decide : W_CAP_EFF_MAX≤554))
  rcases fits with ⟨b0,b1,j0,j1,t0,t1⟩
  exact ⟨root_rates_77 ctx wSubTree24k_valid b2Tree24k_valid b2Tree24k_bounds b0 b1 j0 j1 t0 t1 hb hj own hM hc,
    fun type => breakpoint_bound_77 ctx wSubTree24k_valid b2Tree24k_valid b2Tree24k_bounds b0 b1 j0 j1 t0 t1 hb hj own hM type hc⟩

end Koala6977.Low.Primary
namespace Koala6977.Low.Primary
open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_Alpha
open Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_V4 Koala6978.Jet4.Subcase2bTables24k
open Koala6977.Low.Mark Koala6977.Low.Cover

abbrev RootStore := Store TileCert (fun t => checkTileWrap24k t=true)
def highW (s : Bounds) := s.bh+5*s.jh+9*s.th
def highBox (s : Bounds) := g0Box s.bh s.jh s.th

def excessOK (s : Bounds) (ex : Nat) : Bool :=
  let w := shapeW s
  0<w && 0<s.tl && s.th≤22 && checkExNumNFast (highW s) s.tl (capW8000F w)
    (highBox s) (mkBAGram (highBox s)) ex

theorem excess_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)
    (mass : capW8000 ctx.CW*CAP_UNIT≤ctx.M) {s : Bounds} {ex : Nat}
    (f : FitsG ctx s) (seen : excessOK s ex = true) :
    EX_DEN*(∑ i ∈ ctx.T,(ctx.vP i ctx.g0-1)*ctx.w i) ≤ ex*ctx.M := by
  simp only [excessOK,Bool.and_eq_true,decide_eq_true_eq] at seen
  obtain ⟨⟨⟨hw,ht⟩,th⟩,chk⟩ := seen
  have wl := shapeW_le f
  have wh : ctx.CW≤highW s := by unfold FitsG Cover.Fits at f;unfold highW Subcase2bCtx.CW linWeight;omega
  exact ctx.checkExNumN_sound ht f.2.2.2.2.1 f.2.1 f.2.2.2.1 f.2.2.2.2.2 th hw wl wh
    ((Nat.mul_le_mul_right CAP_UNIT (capW8000_mono wl)).trans mass) (checkExNumNFast_imp chk)

def alternate (p : Params) (a : Array Nat) : Bool :=
  checkAlphaAllN24kFast p.w (capW8000 p.w) (markBox p) (mkBAGram (markBox p)) globalOwnW24k[p.w-1]! a

def mergeOK (old extra dst : Array Nat) : Bool :=
  (List.range 14).all fun i => min old[i]! extra[i]! ≤ dst[i]!

structure TileNode where
  p : Params
  root : Nat
  ex : Nat
  a : Array Nat
  exBox : Bounds
  extra : Array Nat
deriving Inhabited

def TileNode.ok (roots : RootStore) (n : TileNode) : Bool :=
  match roots.get n.root with
  | none => false
  | some root => paramsOK n.p && insideBox (paramsBox n.p) (tileBox root) &&
      (root.ex_num≤n.ex || (insideBox (paramsBox n.p) n.exBox && excessOK n.exBox n.ex)) &&
      (root.alpha_N==n.a || (n.p.w≤554 && alternate n.p n.extra && mergeOK root.alpha_N n.extra n.a))

theorem node_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)
    (bent : Bent ctx) (mass : capW8000 ctx.CW*CAP_UNIT≤ctx.M)
    {roots : RootStore} {n : TileNode} (hc : n.ok roots=true) (hf : FitsG ctx (paramsBox n.p)) :
    ParamFacts ctx n.p ∧ Alpha.Rates ctx n.ex n.a := by
  unfold TileNode.ok at hc
  split at hc
  · contradiction
  · rename_i root hr
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    obtain ⟨⟨⟨hp,box⟩,hex⟩,ha⟩ := hc
    have f := params_sound ctx hp hf mass
    have old := (root_sound ctx bent mass root (roots.sound _ _ hr) (fits_larger box hf)).1
    refine ⟨f,?_,?_⟩
    · rcases hex with h | ⟨inside,price⟩
      · exact old.excess.trans (Nat.mul_le_mul_right _ h)
      · exact excess_sound ctx mass (fits_larger inside hf) price
    · rcases ha with heq | ⟨⟨h554,hnew⟩,hmerge⟩
      · rw [←heq]; exact old.slopes
      · have own := globalOwnW24k_valid ctx bent f.posW f.use.minW h554
        have rates := (checkAlphaAllN24kFast_sound ctx (f.posT.trans (f.use.lowerT.trans f.use.upperT))
          f.posW f.use.upperB f.use.upperJ f.use.upperT (f.count ▸ f.use.mass) own hnew).2.2
        intro g hg hn ht i hi
        have a := old.slopes g hg hn ht i hi
        have b := rates g hg hn ht i hi
        have h := of_decide_eq_true (List.all_eq_true.mp hmerge i (List.mem_range.mpr hi))
        by_cases ord : root.alpha_N[i]!≤n.extra[i]!
        · rw [min_eq_left ord] at h
          exact a.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))
        · rw [min_eq_right (Nat.le_of_not_ge ord)] at h
          exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

end Koala6977.Low.Primary
