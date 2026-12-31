import ProximityPrize.SubmissionLower.CornerDispatch7117
import ProximityPrize.SubmissionLower.CornerBooks4
import ProximityPrize.SubmissionLower.MassBooks12
import ProximityPrize.SubmissionLower.SpeedBooks5

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section Iris71.Dual Ribbon.Store

private theorem sharedTax : Edge72.Checks tariffC0.tax := by decide +kernel

private theorem neg_band {i : Bin} {tab : Layers (value 11130545)}
    (ht : tightCorner i = false) (b : CornerBands i tab) : Dneg.Covers tab := by
  rw [CornerBands, ht, if_neg (by decide : ¬ false = true)] at b
  exact MultiBand.ofRefusal b Dneg_ok

private theorem pos_band {i : Bin} {L R : ℕ} {tab : Layers (value 11130545)}
    (ht : tightCorner i = true) (hr : tierRange i = (L, R))
    (b : CornerBands i tab) : (MultiBand.slice 11130545 2048 L R).Covers tab := by
  rw [CornerBands, ht, if_pos rfl, hr] at b
  exact b

private theorem prependDisp {i : Bin} {l : List Bin} {tab : Layers (value 11130545)}
    (h : CornerBands i tab → CornerDispatch i tab)
    (t : ∀ j ∈ l, CornerBands j tab → CornerDispatch j tab) :
    ∀ j ∈ i :: l, CornerBands j tab → CornerDispatch j tab := by
  intro j hj hb
  rcases List.mem_cons.mp hj with rfl | hj
  · exact h hb
  · exact t j hj hb

private theorem var_C0 : CornerVariant cb0 cellC0 0 :=
  ⟨(capZero_eq (c:=cellC0) (fun _ => rfl)).symm ▸ sealC0, ⟨2555200113299453860, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨196, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb0 {tab : Layers (value 11130545)} (hb : CornerBands cb0 tab) :
    CornerDispatch cb0 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC0, g0C0, cellC0, var_C0, verifiedC0⟩

private theorem var_C1 : CornerVariant cb1 cellC1 0 :=
  ⟨(capZero_eq (c:=cellC1) (fun _ => rfl)).symm ▸ sealC1, ⟨2557877569841286229, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨218, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb1 {tab : Layers (value 11130545)} (hb : CornerBands cb1 tab) :
    CornerDispatch cb1 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC1, g0C1, cellC1, var_C1, verifiedC1⟩

private theorem var_C2 : CornerVariant cb2 cellC2 0 :=
  ⟨(capZero_eq (c:=cellC2) (fun _ => rfl)).symm ▸ sealC2, ⟨2553125735070372674, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨225, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb2 {tab : Layers (value 11130545)} (hb : CornerBands cb2 tab) :
    CornerDispatch cb2 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC2, g0C2, cellC2, var_C2, verifiedC2⟩

private theorem var_C3 : CornerVariant cb3 cellC3 0 :=
  ⟨(capZero_eq (c:=cellC3) (fun _ => rfl)).symm ▸ sealC3, ⟨2554832600420354802, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC3.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb3 {tab : Layers (value 11130545)} (hb : CornerBands cb3 tab) :
    CornerDispatch cb3 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC3, g0C3, cellC3, var_C3, verifiedC3⟩

private theorem var_C4 : CornerVariant cb4 cellC4 0 :=
  ⟨(capZero_eq (c:=cellC4) (fun _ => rfl)).symm ▸ sealC4, ⟨2554241033285242130, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC4.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb4 {tab : Layers (value 11130545)} (hb : CornerBands cb4 tab) :
    CornerDispatch cb4 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC4, g0C4, cellC4, var_C4, verifiedC4⟩

private theorem var_C5 : CornerVariant cb5 cellC5 0 :=
  ⟨(capZero_eq (c:=cellC5) (fun _ => rfl)).symm ▸ sealC5, ⟨2553366513844780937, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC5.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb5 {tab : Layers (value 11130545)} (hb : CornerBands cb5 tab) :
    CornerDispatch cb5 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC5, g0C5, cellC5, var_C5, verifiedC5⟩

private theorem var_C6 : CornerVariant cb6 cellC6 0 :=
  ⟨(capZero_eq (c:=cellC6) (fun _ => rfl)).symm ▸ sealC6, ⟨2552621891013774684, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC6.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb6 {tab : Layers (value 11130545)} (hb : CornerBands cb6 tab) :
    CornerDispatch cb6 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC6, g0C6, cellC6, var_C6, verifiedC6⟩

private theorem var_C7 : CornerVariant cb7 cellC7 0 :=
  ⟨(capZero_eq (c:=cellC7) (fun _ => rfl)).symm ▸ sealC7, ⟨2551999014220968126, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC7.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb7 {tab : Layers (value 11130545)} (hb : CornerBands cb7 tab) :
    CornerDispatch cb7 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC7, g0C7, cellC7, var_C7, verifiedC7⟩

private theorem var_C8 : CornerVariant cb8 cellC8 0 :=
  ⟨(capZero_eq (c:=cellC8) (fun _ => rfl)).symm ▸ sealC8, ⟨2551055832385277138, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC8.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb8 {tab : Layers (value 11130545)} (hb : CornerBands cb8 tab) :
    CornerDispatch cb8 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC8, g0C8, cellC8, var_C8, verifiedC8⟩

private theorem var_C9 : CornerVariant cb9 cellC9 0 :=
  ⟨(capZero_eq (c:=cellC9) (fun _ => rfl)).symm ▸ sealC9, ⟨2551003148111518025, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC9.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb9 {tab : Layers (value 11130545)} (hb : CornerBands cb9 tab) :
    CornerDispatch cb9 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC9, g0C9, cellC9, var_C9, verifiedC9⟩

private theorem var_C10 : CornerVariant cb10 cellC10 0 :=
  ⟨(capZero_eq (c:=cellC10) (fun _ => rfl)).symm ▸ sealC10, ⟨2550456255685039003, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC10.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb10 {tab : Layers (value 11130545)} (hb : CornerBands cb10 tab) :
    CornerDispatch cb10 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC10, g0C10, cellC10, var_C10, verifiedC10⟩

private theorem var_C11 : CornerVariant cb11 cellC11 0 :=
  ⟨(capZero_eq (c:=cellC11) (fun _ => rfl)).symm ▸ sealC11, ⟨2549976310444187398, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC11.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb11 {tab : Layers (value 11130545)} (hb : CornerBands cb11 tab) :
    CornerDispatch cb11 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC11, g0C11, cellC11, var_C11, verifiedC11⟩

private theorem var_C12 : CornerVariant cb12 cellC12 0 :=
  ⟨(capZero_eq (c:=cellC12) (fun _ => rfl)).symm ▸ sealC12, ⟨2549378243432650043, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC12.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb12 {tab : Layers (value 11130545)} (hb : CornerBands cb12 tab) :
    CornerDispatch cb12 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC12, g0C12, cellC12, var_C12, verifiedC12⟩

private theorem var_C13 : CornerVariant cb13 cellC13 0 :=
  ⟨(capZero_eq (c:=cellC13) (fun _ => rfl)).symm ▸ sealC13, ⟨2548551418142155748, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC13.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb13 {tab : Layers (value 11130545)} (hb : CornerBands cb13 tab) :
    CornerDispatch cb13 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC13, g0C13, cellC13, var_C13, verifiedC13⟩

private theorem var_C14 : CornerVariant cb14 cellC14 0 :=
  ⟨(capZero_eq (c:=cellC14) (fun _ => rfl)).symm ▸ sealC14, ⟨2547824489524957990, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC14.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb14 {tab : Layers (value 11130545)} (hb : CornerBands cb14 tab) :
    CornerDispatch cb14 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC14, g0C14, cellC14, var_C14, verifiedC14⟩

private theorem var_C15 : CornerVariant cb15 cellC15 0 :=
  ⟨(capZero_eq (c:=cellC15) (fun _ => rfl)).symm ▸ sealC15, ⟨2546542793804510602, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC15.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb15 {tab : Layers (value 11130545)} (hb : CornerBands cb15 tab) :
    CornerDispatch cb15 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC15, g0C15, cellC15, var_C15, verifiedC15⟩

private theorem var_C16 : CornerVariant cb16 cellC16 0 :=
  ⟨(capZero_eq (c:=cellC16) (fun _ => rfl)).symm ▸ sealC16, ⟨2545306855090929644, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellC16.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cb16 {tab : Layers (value 11130545)} (hb : CornerBands cb16 tab) :
    CornerDispatch cb16 tab :=
  .plain ⟨Dneg, neg_band (by decide) hb, pkgC16, g0C16, cellC16, var_C16, verifiedC16⟩

private theorem var_y0U : CornerVariant cby0U celly0U 0 :=
  ⟨(capZero_eq (c:=celly0U) (fun _ => rfl)).symm ▸ sealy0U, ⟨2551153547315361990, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly0U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby0U {tab : Layers (value 11130545)} (hb : CornerBands cby0U tab) :
    CornerDispatch cby0U tab :=
  .plain ⟨Dy0U, pos_band (by decide) (by decide) hb, pkgy0U, g0y0U, celly0U, var_y0U, verifiedy0U⟩

private theorem var_y1U : CornerVariant cby1U celly1U 0 :=
  ⟨(capZero_eq (c:=celly1U) (fun _ => rfl)).symm ▸ sealy1U, ⟨2551555878483945899, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly1U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby1U {tab : Layers (value 11130545)} (hb : CornerBands cby1U tab) :
    CornerDispatch cby1U tab :=
  .plain ⟨Dy1U, pos_band (by decide) (by decide) hb, pkgy1U, g0y1U, celly1U, var_y1U, verifiedy1U⟩

private theorem var_y2A : CornerVariant cby2A celly2A 35 :=
  ⟨(capPos celly2A (hcap:=35) (by decide)).symm ▸ sealy2A, ⟨2542622621276198616, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y2B : CornerVariant cby2A celly2B 0 :=
  ⟨(capZero_eq (c:=celly2B) (fun _ => rfl)).symm ▸ sealy2B, ⟨2542543050502771495, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby2A {tab : Layers (value 11130545)} (hb : CornerBands cby2A tab) :
    CornerDispatch cby2A tab :=
  .splitAB
    ⟨Dy2A, pos_band (by decide) (by decide) hb, pkgy2A, g0y2A, celly2A, var_y2A, verifiedy2A⟩
    ⟨Dy2B, pos_band (by decide) (by decide) hb, pkgy2B, g0y2B, celly2B, extray2B, latey2B, var_y2B, verifiedy2B⟩
    rfl 248 (show pkgy2B.outer.has (cby2A.stop+1) 44600000000 1 248 = true by decide +kernel)

private theorem var_y3_0U : CornerVariant cby3_0U celly3_0U 0 :=
  ⟨(capZero_eq (c:=celly3_0U) (fun _ => rfl)).symm ▸ sealy3_0U, ⟨2548751705110837699, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly3_0U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby3_0U {tab : Layers (value 11130545)} (hb : CornerBands cby3_0U tab) :
    CornerDispatch cby3_0U tab :=
  .plain ⟨Dy3_0U, pos_band (by decide) (by decide) hb, pkgy3_0U, g0y3_0U, celly3_0U, var_y3_0U, verifiedy3_0U⟩

private theorem var_y3_2A : CornerVariant cby3_2A celly3_2A 35 :=
  ⟨(capPos celly3_2A (hcap:=35) (by decide)).symm ▸ sealy3_2A, ⟨2516184717455261436, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly3_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y3_2B : CornerVariant cby3_2A celly3_2B 0 :=
  ⟨(capZero_eq (c:=celly3_2B) (fun _ => rfl)).symm ▸ sealy3_2B, ⟨2516180932393024691, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly3_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby3_2A {tab : Layers (value 11130545)} (hb : CornerBands cby3_2A tab) :
    CornerDispatch cby3_2A tab :=
  .splitAB
    ⟨Dy3_2A, pos_band (by decide) (by decide) hb, pkgy3_2A, g0y3_2A, celly3_2A, var_y3_2A, verifiedy3_2A⟩
    ⟨Dy3_2B, pos_band (by decide) (by decide) hb, pkgy3_2B, g0y3_2B, celly3_2B, extray3_2B, latey3_2B, var_y3_2B, verifiedy3_2B⟩
    rfl 212 (show pkgy3_2B.outer.has (cby3_2A.stop+1) 44600000000 1 212 = true by decide +kernel)

private theorem var_y4_0A : CornerVariant cby4_0A celly4_0A 35 :=
  ⟨(capPos celly4_0A (hcap:=35) (by decide)).symm ▸ sealy4_0A, ⟨2549371044837091441, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y4_0B : CornerVariant cby4_0A celly4_0B 0 :=
  ⟨(capZero_eq (c:=celly4_0B) (fun _ => rfl)).symm ▸ sealy4_0B, ⟨2549587766809646376, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby4_0A {tab : Layers (value 11130545)} (hb : CornerBands cby4_0A tab) :
    CornerDispatch cby4_0A tab :=
  .splitAB
    ⟨Dy4_0A, pos_band (by decide) (by decide) hb, pkgy4_0A, g0y4_0A, celly4_0A, var_y4_0A, verifiedy4_0A⟩
    ⟨Dy4_0B, pos_band (by decide) (by decide) hb, pkgy4_0B, g0y4_0B, celly4_0B, extray4_0B, latey4_0B, var_y4_0B, verifiedy4_0B⟩
    rfl 244 (show pkgy4_0B.outer.has (cby4_0A.stop+1) 44600000000 1 244 = true by decide +kernel)

private theorem var_y4_1A : CornerVariant cby4_1A celly4_1A 35 :=
  ⟨(capPos celly4_1A (hcap:=35) (by decide)).symm ▸ sealy4_1A, ⟨2547832684584269072, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y4_1B : CornerVariant cby4_1A celly4_1B 0 :=
  ⟨(capZero_eq (c:=celly4_1B) (fun _ => rfl)).symm ▸ sealy4_1B, ⟨2548655931982683211, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby4_1A {tab : Layers (value 11130545)} (hb : CornerBands cby4_1A tab) :
    CornerDispatch cby4_1A tab :=
  .splitAB
    ⟨Dy4_1A, pos_band (by decide) (by decide) hb, pkgy4_1A, g0y4_1A, celly4_1A, var_y4_1A, verifiedy4_1A⟩
    ⟨Dy4_1B, pos_band (by decide) (by decide) hb, pkgy4_1B, g0y4_1B, celly4_1B, extray4_1B, latey4_1B, var_y4_1B, verifiedy4_1B⟩
    rfl 238 (show pkgy4_1B.outer.has (cby4_1A.stop+1) 44600000000 1 238 = true by decide +kernel)

private theorem var_y4_2A : CornerVariant cby4_2A celly4_2A 35 :=
  ⟨(capPos celly4_2A (hcap:=35) (by decide)).symm ▸ sealy4_2A, ⟨2541334121657527027, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y4_2B : CornerVariant cby4_2A celly4_2B 0 :=
  ⟨(capZero_eq (c:=celly4_2B) (fun _ => rfl)).symm ▸ sealy4_2B, ⟨2542263350009092085, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby4_2A {tab : Layers (value 11130545)} (hb : CornerBands cby4_2A tab) :
    CornerDispatch cby4_2A tab :=
  .splitAB
    ⟨Dy4_2A, pos_band (by decide) (by decide) hb, pkgy4_2A, g0y4_2A, celly4_2A, var_y4_2A, verifiedy4_2A⟩
    ⟨Dy4_2B, pos_band (by decide) (by decide) hb, pkgy4_2B, g0y4_2B, celly4_2B, extray4_2B, latey4_2B, var_y4_2B, verifiedy4_2B⟩
    rfl 211 (show pkgy4_2B.outer.has (cby4_2A.stop+1) 44600000000 1 211 = true by decide +kernel)

private theorem var_y4_3A : CornerVariant cby4_3A celly4_3A 35 :=
  ⟨(capPos celly4_3A (hcap:=35) (by decide)).symm ▸ sealy4_3A, ⟨2536960114943551724, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y4_3B : CornerVariant cby4_3A celly4_3B 0 :=
  ⟨(capZero_eq (c:=celly4_3B) (fun _ => rfl)).symm ▸ sealy4_3B, ⟨2537141660086008256, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby4_3A {tab : Layers (value 11130545)} (hb : CornerBands cby4_3A tab) :
    CornerDispatch cby4_3A tab :=
  .splitAB
    ⟨Dy4_3A, pos_band (by decide) (by decide) hb, pkgy4_3A, g0y4_3A, celly4_3A, var_y4_3A, verifiedy4_3A⟩
    ⟨Dy4_3B, pos_band (by decide) (by decide) hb, pkgy4_3B, g0y4_3B, celly4_3B, extray4_3B, latey4_3B, var_y4_3B, verifiedy4_3B⟩
    rfl 194 (show pkgy4_3B.outer.has (cby4_3A.stop+1) 44600000000 1 194 = true by decide +kernel)

private theorem var_m4_4A : CornerVariant cbm4_4A cellm4_4A 35 :=
  ⟨(capPos cellm4_4A (hcap:=35) (by decide)).symm ▸ sealm4_4A, ⟨2527328929852329832, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm4_4A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m4_4B : CornerVariant cbm4_4A cellm4_4B 0 :=
  ⟨(capZero_eq (c:=cellm4_4B) (fun _ => rfl)).symm ▸ sealm4_4B, ⟨2527350339849361394, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm4_4B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm4_4A {tab : Layers (value 11130545)} (hb : CornerBands cbm4_4A tab) :
    CornerDispatch cbm4_4A tab :=
  .splitAB
    ⟨Dm4_4A, pos_band (by decide) (by decide) hb, pkgm4_4A, g0m4_4A, cellm4_4A, var_m4_4A, verifiedm4_4A⟩
    ⟨Dm4_4B, pos_band (by decide) (by decide) hb, pkgm4_4B, g0m4_4B, cellm4_4B, extram4_4B, latem4_4B, var_m4_4B, verifiedm4_4B⟩
    rfl 175 (show pkgm4_4B.outer.has (cbm4_4A.stop+1) 44600000000 1 175 = true by decide +kernel)

private theorem var_y4_5U : CornerVariant cby4_5U celly4_5U 0 :=
  ⟨(capZero_eq (c:=celly4_5U) (fun _ => rfl)).symm ▸ sealy4_5U, ⟨2515106935598465482, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly4_5U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby4_5U {tab : Layers (value 11130545)} (hb : CornerBands cby4_5U tab) :
    CornerDispatch cby4_5U tab :=
  .plain ⟨Dy4_5U, pos_band (by decide) (by decide) hb, pkgy4_5U, g0y4_5U, celly4_5U, var_y4_5U, verifiedy4_5U⟩

private theorem var_y5_0A : CornerVariant cby5_0A celly5_0A 35 :=
  ⟨(capPos celly5_0A (hcap:=35) (by decide)).symm ▸ sealy5_0A, ⟨2549144565186189022, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly5_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y5_0B : CornerVariant cby5_0A celly5_0B 0 :=
  ⟨(capZero_eq (c:=celly5_0B) (fun _ => rfl)).symm ▸ sealy5_0B, ⟨2549360372174493913, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly5_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby5_0A {tab : Layers (value 11130545)} (hb : CornerBands cby5_0A tab) :
    CornerDispatch cby5_0A tab :=
  .splitAB
    ⟨Dy5_0A, pos_band (by decide) (by decide) hb, pkgy5_0A, g0y5_0A, celly5_0A, var_y5_0A, verifiedy5_0A⟩
    ⟨Dy5_0B, pos_band (by decide) (by decide) hb, pkgy5_0B, g0y5_0B, celly5_0B, extray5_0B, latey5_0B, var_y5_0B, verifiedy5_0B⟩
    rfl 243 (show pkgy5_0B.outer.has (cby5_0A.stop+1) 44600000000 1 243 = true by decide +kernel)

private theorem var_y5_1A : CornerVariant cby5_1A celly5_1A 35 :=
  ⟨(capPos celly5_1A (hcap:=35) (by decide)).symm ▸ sealy5_1A, ⟨2547650209805144706, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly5_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y5_1B : CornerVariant cby5_1A celly5_1B 0 :=
  ⟨(capZero_eq (c:=celly5_1B) (fun _ => rfl)).symm ▸ sealy5_1B, ⟨2548238362247455089, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly5_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby5_1A {tab : Layers (value 11130545)} (hb : CornerBands cby5_1A tab) :
    CornerDispatch cby5_1A tab :=
  .splitAB
    ⟨Dy5_1A, pos_band (by decide) (by decide) hb, pkgy5_1A, g0y5_1A, celly5_1A, var_y5_1A, verifiedy5_1A⟩
    ⟨Dy5_1B, pos_band (by decide) (by decide) hb, pkgy5_1B, g0y5_1B, celly5_1B, extray5_1B, latey5_1B, var_y5_1B, verifiedy5_1B⟩
    rfl 235 (show pkgy5_1B.outer.has (cby5_1A.stop+1) 44600000000 1 235 = true by decide +kernel)

private theorem var_y6_0A : CornerVariant cby6_0A celly6_0A 35 :=
  ⟨(capPos celly6_0A (hcap:=35) (by decide)).symm ▸ sealy6_0A, ⟨2549096958263970722, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y6_0B : CornerVariant cby6_0A celly6_0B 0 :=
  ⟨(capZero_eq (c:=celly6_0B) (fun _ => rfl)).symm ▸ sealy6_0B, ⟨2549812113057948466, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby6_0A {tab : Layers (value 11130545)} (hb : CornerBands cby6_0A tab) :
    CornerDispatch cby6_0A tab :=
  .splitAB
    ⟨Dy6_0A, pos_band (by decide) (by decide) hb, pkgy6_0A, g0y6_0A, celly6_0A, var_y6_0A, verifiedy6_0A⟩
    ⟨Dy6_0B, pos_band (by decide) (by decide) hb, pkgy6_0B, g0y6_0B, celly6_0B, extray6_0B, latey6_0B, var_y6_0B, verifiedy6_0B⟩
    rfl 241 (show pkgy6_0B.outer.has (cby6_0A.stop+1) 44600000000 1 241 = true by decide +kernel)

private theorem var_y6_1A : CornerVariant cby6_1A celly6_1A 35 :=
  ⟨(capPos celly6_1A (hcap:=35) (by decide)).symm ▸ sealy6_1A, ⟨2548019652515752781, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y6_1B : CornerVariant cby6_1A celly6_1B 0 :=
  ⟨(capZero_eq (c:=celly6_1B) (fun _ => rfl)).symm ▸ sealy6_1B, ⟨2548201196138895076, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby6_1A {tab : Layers (value 11130545)} (hb : CornerBands cby6_1A tab) :
    CornerDispatch cby6_1A tab :=
  .splitAB
    ⟨Dy6_1A, pos_band (by decide) (by decide) hb, pkgy6_1A, g0y6_1A, celly6_1A, var_y6_1A, verifiedy6_1A⟩
    ⟨Dy6_1B, pos_band (by decide) (by decide) hb, pkgy6_1B, g0y6_1B, celly6_1B, extray6_1B, latey6_1B, var_y6_1B, verifiedy6_1B⟩
    rfl 236 (show pkgy6_1B.outer.has (cby6_1A.stop+1) 44600000000 1 236 = true by decide +kernel)

private theorem var_y6_2A : CornerVariant cby6_2A celly6_2A 35 :=
  ⟨(capPos celly6_2A (hcap:=35) (by decide)).symm ▸ sealy6_2A, ⟨2541823305076450007, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y6_2B : CornerVariant cby6_2A celly6_2B 0 :=
  ⟨(capZero_eq (c:=celly6_2B) (fun _ => rfl)).symm ▸ sealy6_2B, ⟨2542322872885412216, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly6_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby6_2A {tab : Layers (value 11130545)} (hb : CornerBands cby6_2A tab) :
    CornerDispatch cby6_2A tab :=
  .splitAB
    ⟨Dy6_2A, pos_band (by decide) (by decide) hb, pkgy6_2A, g0y6_2A, celly6_2A, var_y6_2A, verifiedy6_2A⟩
    ⟨Dy6_2B, pos_band (by decide) (by decide) hb, pkgy6_2B, g0y6_2B, celly6_2B, extray6_2B, latey6_2B, var_y6_2B, verifiedy6_2B⟩
    rfl 209 (show pkgy6_2B.outer.has (cby6_2A.stop+1) 44600000000 1 209 = true by decide +kernel)

private theorem var_m6_3A : CornerVariant cbm6_3A cellm6_3A 35 :=
  ⟨(capPos cellm6_3A (hcap:=35) (by decide)).symm ▸ sealm6_3A, ⟨2536666790451024852, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm6_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m6_3B : CornerVariant cbm6_3A cellm6_3B 0 :=
  ⟨(capZero_eq (c:=cellm6_3B) (fun _ => rfl)).symm ▸ sealm6_3B, ⟨2536867356289279405, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm6_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm6_3A {tab : Layers (value 11130545)} (hb : CornerBands cbm6_3A tab) :
    CornerDispatch cbm6_3A tab :=
  .splitAB
    ⟨Dm6_3A, pos_band (by decide) (by decide) hb, pkgm6_3A, g0m6_3A, cellm6_3A, var_m6_3A, verifiedm6_3A⟩
    ⟨Dm6_3B, pos_band (by decide) (by decide) hb, pkgm6_3B, g0m6_3B, cellm6_3B, extram6_3B, latem6_3B, var_m6_3B, verifiedm6_3B⟩
    rfl 191 (show pkgm6_3B.outer.has (cbm6_3A.stop+1) 44600000000 1 191 = true by decide +kernel)

private theorem var_y7_0A : CornerVariant cby7_0A celly7_0A 35 :=
  ⟨(capPos celly7_0A (hcap:=35) (by decide)).symm ▸ sealy7_0A, ⟨2548810213830281358, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y7_0B : CornerVariant cby7_0A celly7_0B 0 :=
  ⟨(capZero_eq (c:=celly7_0B) (fun _ => rfl)).symm ▸ sealy7_0B, ⟨2549761526489179088, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby7_0A {tab : Layers (value 11130545)} (hb : CornerBands cby7_0A tab) :
    CornerDispatch cby7_0A tab :=
  .splitAB
    ⟨Dy7_0A, pos_band (by decide) (by decide) hb, pkgy7_0A, g0y7_0A, celly7_0A, var_y7_0A, verifiedy7_0A⟩
    ⟨Dy7_0B, pos_band (by decide) (by decide) hb, pkgy7_0B, g0y7_0B, celly7_0B, extray7_0B, latey7_0B, var_y7_0B, verifiedy7_0B⟩
    rfl 241 (show pkgy7_0B.outer.has (cby7_0A.stop+1) 44600000000 1 241 = true by decide +kernel)

private theorem var_y7_1A : CornerVariant cby7_1A celly7_1A 35 :=
  ⟨(capPos celly7_1A (hcap:=35) (by decide)).symm ▸ sealy7_1A, ⟨2547900644201625037, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y7_1B : CornerVariant cby7_1A celly7_1B 0 :=
  ⟨(capZero_eq (c:=celly7_1B) (fun _ => rfl)).symm ▸ sealy7_1B, ⟨2548143298738142510, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby7_1A {tab : Layers (value 11130545)} (hb : CornerBands cby7_1A tab) :
    CornerDispatch cby7_1A tab :=
  .splitAB
    ⟨Dy7_1A, pos_band (by decide) (by decide) hb, pkgy7_1A, g0y7_1A, celly7_1A, var_y7_1A, verifiedy7_1A⟩
    ⟨Dy7_1B, pos_band (by decide) (by decide) hb, pkgy7_1B, g0y7_1B, celly7_1B, extray7_1B, latey7_1B, var_y7_1B, verifiedy7_1B⟩
    rfl 234 (show pkgy7_1B.outer.has (cby7_1A.stop+1) 44600000000 1 234 = true by decide +kernel)

private theorem var_y7_2A : CornerVariant cby7_2A celly7_2A 35 :=
  ⟨(capPos celly7_2A (hcap:=35) (by decide)).symm ▸ sealy7_2A, ⟨2541784706550865789, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y7_2B : CornerVariant cby7_2A celly7_2B 0 :=
  ⟨(capZero_eq (c:=celly7_2B) (fun _ => rfl)).symm ▸ sealy7_2B, ⟨2542150546058465577, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly7_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby7_2A {tab : Layers (value 11130545)} (hb : CornerBands cby7_2A tab) :
    CornerDispatch cby7_2A tab :=
  .splitAB
    ⟨Dy7_2A, pos_band (by decide) (by decide) hb, pkgy7_2A, g0y7_2A, celly7_2A, var_y7_2A, verifiedy7_2A⟩
    ⟨Dy7_2B, pos_band (by decide) (by decide) hb, pkgy7_2B, g0y7_2B, celly7_2B, extray7_2B, latey7_2B, var_y7_2B, verifiedy7_2B⟩
    rfl 340 (show pkgy7_2B.outer.has (cby7_2A.stop+1) 44600000000 1 340 = true by decide +kernel)

private theorem var_y8_0A : CornerVariant cby8_0A celly8_0A 35 :=
  ⟨(capPos celly8_0A (hcap:=35) (by decide)).symm ▸ sealy8_0A, ⟨2549511308855556345, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y8_0B : CornerVariant cby8_0A celly8_0B 0 :=
  ⟨(capZero_eq (c:=celly8_0B) (fun _ => rfl)).symm ▸ sealy8_0B, ⟨2549718619883750009, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby8_0A {tab : Layers (value 11130545)} (hb : CornerBands cby8_0A tab) :
    CornerDispatch cby8_0A tab :=
  .splitAB
    ⟨Dy8_0A, pos_band (by decide) (by decide) hb, pkgy8_0A, g0y8_0A, celly8_0A, var_y8_0A, verifiedy8_0A⟩
    ⟨Dy8_0B, pos_band (by decide) (by decide) hb, pkgy8_0B, g0y8_0B, celly8_0B, extray8_0B, latey8_0B, var_y8_0B, verifiedy8_0B⟩
    rfl 386 (show pkgy8_0B.outer.has (cby8_0A.stop+1) 44600000000 1 386 = true by decide +kernel)

private theorem var_y8_1A : CornerVariant cby8_1A celly8_1A 35 :=
  ⟨(capPos celly8_1A (hcap:=35) (by decide)).symm ▸ sealy8_1A, ⟨2547931055755428407, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y8_1B : CornerVariant cby8_1A celly8_1B 0 :=
  ⟨(capZero_eq (c:=celly8_1B) (fun _ => rfl)).symm ▸ sealy8_1B, ⟨2548143374319818834, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby8_1A {tab : Layers (value 11130545)} (hb : CornerBands cby8_1A tab) :
    CornerDispatch cby8_1A tab :=
  .splitAB
    ⟨Dy8_1A, pos_band (by decide) (by decide) hb, pkgy8_1A, g0y8_1A, celly8_1A, var_y8_1A, verifiedy8_1A⟩
    ⟨Dy8_1B, pos_band (by decide) (by decide) hb, pkgy8_1B, g0y8_1B, celly8_1B, extray8_1B, latey8_1B, var_y8_1B, verifiedy8_1B⟩
    rfl 232 (show pkgy8_1B.outer.has (cby8_1A.stop+1) 44600000000 1 232 = true by decide +kernel)

private theorem var_y8_2A : CornerVariant cby8_2A celly8_2A 35 :=
  ⟨(capPos celly8_2A (hcap:=35) (by decide)).symm ▸ sealy8_2A, ⟨2541747103513485030, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y8_2B : CornerVariant cby8_2A celly8_2B 0 :=
  ⟨(capZero_eq (c:=celly8_2B) (fun _ => rfl)).symm ▸ sealy8_2B, ⟨2541979136952555272, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly8_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby8_2A {tab : Layers (value 11130545)} (hb : CornerBands cby8_2A tab) :
    CornerDispatch cby8_2A tab :=
  .splitAB
    ⟨Dy8_2A, pos_band (by decide) (by decide) hb, pkgy8_2A, g0y8_2A, celly8_2A, var_y8_2A, verifiedy8_2A⟩
    ⟨Dy8_2B, pos_band (by decide) (by decide) hb, pkgy8_2B, g0y8_2B, celly8_2B, extray8_2B, latey8_2B, var_y8_2B, verifiedy8_2B⟩
    rfl 339 (show pkgy8_2B.outer.has (cby8_2A.stop+1) 44600000000 1 339 = true by decide +kernel)

private theorem var_l8_4A : CornerVariant cbl8_4A celll8_4A 35 :=
  ⟨(capPos celll8_4A (hcap:=35) (by decide)).symm ▸ seall8_4A, ⟨2527027642455953237, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celll8_4A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_l8_4B : CornerVariant cbl8_4A celll8_4B 0 :=
  ⟨(capZero_eq (c:=celll8_4B) (fun _ => rfl)).symm ▸ seall8_4B, ⟨2527210980034076102, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celll8_4B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbl8_4A {tab : Layers (value 11130545)} (hb : CornerBands cbl8_4A tab) :
    CornerDispatch cbl8_4A tab :=
  .splitAB
    ⟨Dl8_4A, pos_band (by decide) (by decide) hb, pkgl8_4A, g0l8_4A, celll8_4A, var_l8_4A, verifiedl8_4A⟩
    ⟨Dl8_4B, pos_band (by decide) (by decide) hb, pkgl8_4B, g0l8_4B, celll8_4B, extral8_4B, latel8_4B, var_l8_4B, verifiedl8_4B⟩
    rfl 171 (show pkgl8_4B.outer.has (cbl8_4A.stop+1) 44600000000 1 171 = true by decide +kernel)

private theorem var_y9_1A : CornerVariant cby9_1A celly9_1A 35 :=
  ⟨(capPos celly9_1A (hcap:=35) (by decide)).symm ▸ sealy9_1A, ⟨2547750349038647407, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y9_1B : CornerVariant cby9_1A celly9_1B 0 :=
  ⟨(capZero_eq (c:=celly9_1B) (fun _ => rfl)).symm ▸ sealy9_1B, ⟨2547856078031672233, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby9_1A {tab : Layers (value 11130545)} (hb : CornerBands cby9_1A tab) :
    CornerDispatch cby9_1A tab :=
  .splitAB
    ⟨Dy9_1A, pos_band (by decide) (by decide) hb, pkgy9_1A, g0y9_1A, celly9_1A, var_y9_1A, verifiedy9_1A⟩
    ⟨Dy9_1B, pos_band (by decide) (by decide) hb, pkgy9_1B, g0y9_1B, celly9_1B, extray9_1B, latey9_1B, var_y9_1B, verifiedy9_1B⟩
    rfl 233 (show pkgy9_1B.outer.has (cby9_1A.stop+1) 44600000000 1 233 = true by decide +kernel)

private theorem var_y9_2A : CornerVariant cby9_2A celly9_2A 35 :=
  ⟨(capPos celly9_2A (hcap:=35) (by decide)).symm ▸ sealy9_2A, ⟨2541617163353812715, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y9_2B : CornerVariant cby9_2A celly9_2B 0 :=
  ⟨(capZero_eq (c:=celly9_2B) (fun _ => rfl)).symm ▸ sealy9_2B, ⟨2541561273699352892, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby9_2A {tab : Layers (value 11130545)} (hb : CornerBands cby9_2A tab) :
    CornerDispatch cby9_2A tab :=
  .splitAB
    ⟨Dy9_2A, pos_band (by decide) (by decide) hb, pkgy9_2A, g0y9_2A, celly9_2A, var_y9_2A, verifiedy9_2A⟩
    ⟨Dy9_2B, pos_band (by decide) (by decide) hb, pkgy9_2B, g0y9_2B, celly9_2B, extray9_2B, latey9_2B, var_y9_2B, verifiedy9_2B⟩
    rfl 209 (show pkgy9_2B.outer.has (cby9_2A.stop+1) 44600000000 1 209 = true by decide +kernel)

private theorem var_y9_3A : CornerVariant cby9_3A celly9_3A 35 :=
  ⟨(capPos celly9_3A (hcap:=35) (by decide)).symm ▸ sealy9_3A, ⟨2536477720312021998, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y9_3B : CornerVariant cby9_3A celly9_3B 0 :=
  ⟨(capZero_eq (c:=celly9_3B) (fun _ => rfl)).symm ▸ sealy9_3B, ⟨2536585723802473109, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby9_3A {tab : Layers (value 11130545)} (hb : CornerBands cby9_3A tab) :
    CornerDispatch cby9_3A tab :=
  .splitAB
    ⟨Dy9_3A, pos_band (by decide) (by decide) hb, pkgy9_3A, g0y9_3A, celly9_3A, var_y9_3A, verifiedy9_3A⟩
    ⟨Dy9_3B, pos_band (by decide) (by decide) hb, pkgy9_3B, g0y9_3B, celly9_3B, extray9_3B, latey9_3B, var_y9_3B, verifiedy9_3B⟩
    rfl 189 (show pkgy9_3B.outer.has (cby9_3A.stop+1) 44600000000 1 189 = true by decide +kernel)

private theorem var_m9_0A : CornerVariant cbm9_0A cellm9_0A 35 :=
  ⟨(capPos cellm9_0A (hcap:=35) (by decide)).symm ▸ sealm9_0A, ⟨2549231007187309116, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm9_0A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m9_0B : CornerVariant cbm9_0A cellm9_0B 0 :=
  ⟨(capZero_eq (c:=cellm9_0B) (fun _ => rfl)).symm ▸ sealm9_0B, ⟨2549570894292803536, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm9_0B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm9_0A {tab : Layers (value 11130545)} (hb : CornerBands cbm9_0A tab) :
    CornerDispatch cbm9_0A tab :=
  .splitAB
    ⟨Dm9_0A, pos_band (by decide) (by decide) hb, pkgm9_0A, g0m9_0A, cellm9_0A, var_m9_0A, verifiedm9_0A⟩
    ⟨Dm9_0B, pos_band (by decide) (by decide) hb, pkgm9_0B, g0m9_0B, cellm9_0B, extram9_0B, latem9_0B, var_m9_0B, verifiedm9_0B⟩
    rfl 239 (show pkgm9_0B.outer.has (cbm9_0A.stop+1) 44600000000 1 239 = true by decide +kernel)

private theorem var_y9_5U : CornerVariant cby9_5U celly9_5U 0 :=
  ⟨(capZero_eq (c:=celly9_5U) (fun _ => rfl)).symm ▸ sealy9_5U, ⟨2514884991563568958, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly9_5U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby9_5U {tab : Layers (value 11130545)} (hb : CornerBands cby9_5U tab) :
    CornerDispatch cby9_5U tab :=
  .plain ⟨Dy9_5U, pos_band (by decide) (by decide) hb, pkgy9_5U, g0y9_5U, celly9_5U, var_y9_5U, verifiedy9_5U⟩

private theorem var_y10_1A : CornerVariant cby10_1A celly10_1A 35 :=
  ⟨(capPos celly10_1A (hcap:=35) (by decide)).symm ▸ sealy10_1A, ⟨2547556226699587868, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly10_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y10_1B : CornerVariant cby10_1A celly10_1B 0 :=
  ⟨(capZero_eq (c:=celly10_1B) (fun _ => rfl)).symm ▸ sealy10_1B, ⟨2547778101787425320, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly10_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby10_1A {tab : Layers (value 11130545)} (hb : CornerBands cby10_1A tab) :
    CornerDispatch cby10_1A tab :=
  .splitAB
    ⟨Dy10_1A, pos_band (by decide) (by decide) hb, pkgy10_1A, g0y10_1A, celly10_1A, var_y10_1A, verifiedy10_1A⟩
    ⟨Dy10_1B, pos_band (by decide) (by decide) hb, pkgy10_1B, g0y10_1B, celly10_1B, extray10_1B, latey10_1B, var_y10_1B, verifiedy10_1B⟩
    rfl 232 (show pkgy10_1B.outer.has (cby10_1A.stop+1) 44600000000 1 232 = true by decide +kernel)

private theorem var_y11_1A : CornerVariant cby11_1A celly11_1A 35 :=
  ⟨(capPos celly11_1A (hcap:=35) (by decide)).symm ▸ sealy11_1A, ⟨2547743049941950158, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly11_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y11_1B : CornerVariant cby11_1A celly11_1B 0 :=
  ⟨(capZero_eq (c:=celly11_1B) (fun _ => rfl)).symm ▸ sealy11_1B, ⟨2547673414802761319, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly11_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby11_1A {tab : Layers (value 11130545)} (hb : CornerBands cby11_1A tab) :
    CornerDispatch cby11_1A tab :=
  .splitAB
    ⟨Dy11_1A, pos_band (by decide) (by decide) hb, pkgy11_1A, g0y11_1A, celly11_1A, var_y11_1A, verifiedy11_1A⟩
    ⟨Dy11_1B, pos_band (by decide) (by decide) hb, pkgy11_1B, g0y11_1B, celly11_1B, extray11_1B, latey11_1B, var_y11_1B, verifiedy11_1B⟩
    rfl 230 (show pkgy11_1B.outer.has (cby11_1A.stop+1) 44600000000 1 230 = true by decide +kernel)

private theorem var_m11_3A : CornerVariant cbm11_3A cellm11_3A 35 :=
  ⟨(capPos cellm11_3A (hcap:=35) (by decide)).symm ▸ sealm11_3A, ⟨2536225826569314605, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m11_3B : CornerVariant cbm11_3A cellm11_3B 0 :=
  ⟨(capZero_eq (c:=cellm11_3B) (fun _ => rfl)).symm ▸ sealm11_3B, ⟨2536275656802726619, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm11_3A {tab : Layers (value 11130545)} (hb : CornerBands cbm11_3A tab) :
    CornerDispatch cbm11_3A tab :=
  .splitAB
    ⟨Dm11_3A, pos_band (by decide) (by decide) hb, pkgm11_3A, g0m11_3A, cellm11_3A, var_m11_3A, verifiedm11_3A⟩
    ⟨Dm11_3B, pos_band (by decide) (by decide) hb, pkgm11_3B, g0m11_3B, cellm11_3B, extram11_3B, latem11_3B, var_m11_3B, verifiedm11_3B⟩
    rfl 189 (show pkgm11_3B.outer.has (cbm11_3A.stop+1) 44600000000 1 189 = true by decide +kernel)

private theorem var_m11_2A : CornerVariant cbm11_2A cellm11_2A 35 :=
  ⟨(capPos cellm11_2A (hcap:=35) (by decide)).symm ▸ sealm11_2A, ⟨2541276616249352215, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m11_2B : CornerVariant cbm11_2A cellm11_2B 0 :=
  ⟨(capZero_eq (c:=cellm11_2B) (fun _ => rfl)).symm ▸ sealm11_2B, ⟨2541308669410737793, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm11_2A {tab : Layers (value 11130545)} (hb : CornerBands cbm11_2A tab) :
    CornerDispatch cbm11_2A tab :=
  .splitAB
    ⟨Dm11_2A, pos_band (by decide) (by decide) hb, pkgm11_2A, g0m11_2A, cellm11_2A, var_m11_2A, verifiedm11_2A⟩
    ⟨Dm11_2B, pos_band (by decide) (by decide) hb, pkgm11_2B, g0m11_2B, cellm11_2B, extram11_2B, latem11_2B, var_m11_2B, verifiedm11_2B⟩
    rfl 206 (show pkgm11_2B.outer.has (cbm11_2A.stop+1) 44600000000 1 206 = true by decide +kernel)

private theorem var_m11_4A : CornerVariant cbm11_4A cellm11_4A 35 :=
  ⟨(capPos cellm11_4A (hcap:=35) (by decide)).symm ▸ sealm11_4A, ⟨2526730648961668948, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_4A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m11_4B : CornerVariant cbm11_4A cellm11_4B 0 :=
  ⟨(capZero_eq (c:=cellm11_4B) (fun _ => rfl)).symm ▸ sealm11_4B, ⟨2526743946881729485, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm11_4B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm11_4A {tab : Layers (value 11130545)} (hb : CornerBands cbm11_4A tab) :
    CornerDispatch cbm11_4A tab :=
  .splitAB
    ⟨Dm11_4A, pos_band (by decide) (by decide) hb, pkgm11_4A, g0m11_4A, cellm11_4A, var_m11_4A, verifiedm11_4A⟩
    ⟨Dm11_4B, pos_band (by decide) (by decide) hb, pkgm11_4B, g0m11_4B, cellm11_4B, extram11_4B, latem11_4B, var_m11_4B, verifiedm11_4B⟩
    rfl 169 (show pkgm11_4B.outer.has (cbm11_4A.stop+1) 44600000000 1 169 = true by decide +kernel)

private theorem var_y12_1A : CornerVariant cby12_1A celly12_1A 35 :=
  ⟨(capPos celly12_1A (hcap:=35) (by decide)).symm ▸ sealy12_1A, ⟨2547590747420939659, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly12_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y12_1B : CornerVariant cby12_1A celly12_1B 0 :=
  ⟨(capZero_eq (c:=celly12_1B) (fun _ => rfl)).symm ▸ sealy12_1B, ⟨2547560920182713486, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly12_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby12_1A {tab : Layers (value 11130545)} (hb : CornerBands cby12_1A tab) :
    CornerDispatch cby12_1A tab :=
  .splitAB
    ⟨Dy12_1A, pos_band (by decide) (by decide) hb, pkgy12_1A, g0y12_1A, celly12_1A, var_y12_1A, verifiedy12_1A⟩
    ⟨Dy12_1B, pos_band (by decide) (by decide) hb, pkgy12_1B, g0y12_1B, celly12_1B, extray12_1B, latey12_1B, var_y12_1B, verifiedy12_1B⟩
    rfl 230 (show pkgy12_1B.outer.has (cby12_1A.stop+1) 44600000000 1 230 = true by decide +kernel)

private theorem var_y12_5U : CornerVariant cby12_5U celly12_5U 0 :=
  ⟨(capZero_eq (c:=celly12_5U) (fun _ => rfl)).symm ▸ sealy12_5U, ⟨2514596047015886157, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly12_5U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby12_5U {tab : Layers (value 11130545)} (hb : CornerBands cby12_5U tab) :
    CornerDispatch cby12_5U tab :=
  .plain ⟨Dy12_5U, pos_band (by decide) (by decide) hb, pkgy12_5U, g0y12_5U, celly12_5U, var_y12_5U, verifiedy12_5U⟩

private theorem var_m12_0U : CornerVariant cbm12_0U cellm12_0U 0 :=
  ⟨(capZero_eq (c:=cellm12_0U) (fun _ => rfl)).symm ▸ sealm12_0U, ⟨2549009758324870810, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm12_0U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm12_0U {tab : Layers (value 11130545)} (hb : CornerBands cbm12_0U tab) :
    CornerDispatch cbm12_0U tab :=
  .plain ⟨Dm12_0U, pos_band (by decide) (by decide) hb, pkgm12_0U, g0m12_0U, cellm12_0U, var_m12_0U, verifiedm12_0U⟩

private theorem var_y13_1A : CornerVariant cby13_1A celly13_1A 35 :=
  ⟨(capPos celly13_1A (hcap:=35) (by decide)).symm ▸ sealy13_1A, ⟨2547442235651697415, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly13_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y13_1B : CornerVariant cby13_1A celly13_1B 0 :=
  ⟨(capZero_eq (c:=celly13_1B) (fun _ => rfl)).symm ▸ sealy13_1B, ⟨2547432212727459103, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly13_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby13_1A {tab : Layers (value 11130545)} (hb : CornerBands cby13_1A tab) :
    CornerDispatch cby13_1A tab :=
  .splitAB
    ⟨Dy13_1A, pos_band (by decide) (by decide) hb, pkgy13_1A, g0y13_1A, celly13_1A, var_y13_1A, verifiedy13_1A⟩
    ⟨Dy13_1B, pos_band (by decide) (by decide) hb, pkgy13_1B, g0y13_1B, celly13_1B, extray13_1B, latey13_1B, var_y13_1B, verifiedy13_1B⟩
    rfl 229 (show pkgy13_1B.outer.has (cby13_1A.stop+1) 44600000000 1 229 = true by decide +kernel)

private theorem var_y13_3A : CornerVariant cby13_3A celly13_3A 35 :=
  ⟨(capPos celly13_3A (hcap:=35) (by decide)).symm ▸ sealy13_3A, ⟨2536228275731539738, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly13_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y13_3B : CornerVariant cby13_3A celly13_3B 0 :=
  ⟨(capZero_eq (c:=celly13_3B) (fun _ => rfl)).symm ▸ sealy13_3B, ⟨2536268092866426347, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly13_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby13_3A {tab : Layers (value 11130545)} (hb : CornerBands cby13_3A tab) :
    CornerDispatch cby13_3A tab :=
  .splitAB
    ⟨Dy13_3A, pos_band (by decide) (by decide) hb, pkgy13_3A, g0y13_3A, celly13_3A, var_y13_3A, verifiedy13_3A⟩
    ⟨Dy13_3B, pos_band (by decide) (by decide) hb, pkgy13_3B, g0y13_3B, celly13_3B, extray13_3B, latey13_3B, var_y13_3B, verifiedy13_3B⟩
    rfl 188 (show pkgy13_3B.outer.has (cby13_3A.stop+1) 44600000000 1 188 = true by decide +kernel)

private theorem var_m14_3A : CornerVariant cbm14_3A cellm14_3A 35 :=
  ⟨(capPos cellm14_3A (hcap:=35) (by decide)).symm ▸ sealm14_3A, ⟨2536124923554465421, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m14_3B : CornerVariant cbm14_3A cellm14_3B 0 :=
  ⟨(capZero_eq (c:=cellm14_3B) (fun _ => rfl)).symm ▸ sealm14_3B, ⟨2536124035243818193, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm14_3A {tab : Layers (value 11130545)} (hb : CornerBands cbm14_3A tab) :
    CornerDispatch cbm14_3A tab :=
  .splitAB
    ⟨Dm14_3A, pos_band (by decide) (by decide) hb, pkgm14_3A, g0m14_3A, cellm14_3A, var_m14_3A, verifiedm14_3A⟩
    ⟨Dm14_3B, pos_band (by decide) (by decide) hb, pkgm14_3B, g0m14_3B, cellm14_3B, extram14_3B, latem14_3B, var_m14_3B, verifiedm14_3B⟩
    rfl 187 (show pkgm14_3B.outer.has (cbm14_3A.stop+1) 44600000000 1 187 = true by decide +kernel)

private theorem var_m14_1A : CornerVariant cbm14_1A cellm14_1A 35 :=
  ⟨(capPos cellm14_1A (hcap:=35) (by decide)).symm ▸ sealm14_1A, ⟨2547040863103552332, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_1A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m14_1B : CornerVariant cbm14_1A cellm14_1B 0 :=
  ⟨(capZero_eq (c:=cellm14_1B) (fun _ => rfl)).symm ▸ sealm14_1B, ⟨2547285370854390124, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_1B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm14_1A {tab : Layers (value 11130545)} (hb : CornerBands cbm14_1A tab) :
    CornerDispatch cbm14_1A tab :=
  .splitAB
    ⟨Dm14_1A, pos_band (by decide) (by decide) hb, pkgm14_1A, g0m14_1A, cellm14_1A, var_m14_1A, verifiedm14_1A⟩
    ⟨Dm14_1B, pos_band (by decide) (by decide) hb, pkgm14_1B, g0m14_1B, cellm14_1B, extram14_1B, latem14_1B, var_m14_1B, verifiedm14_1B⟩
    rfl 230 (show pkgm14_1B.outer.has (cbm14_1A.stop+1) 44600000000 1 230 = true by decide +kernel)

private theorem var_y14_2A : CornerVariant cby14_2A celly14_2A 35 :=
  ⟨(capPos celly14_2A (hcap:=35) (by decide)).symm ▸ sealy14_2A, ⟨2540944266196690960, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly14_2A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y14_2B : CornerVariant cby14_2A celly14_2B 0 :=
  ⟨(capZero_eq (c:=celly14_2B) (fun _ => rfl)).symm ▸ sealy14_2B, ⟨2541071427853341284, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly14_2B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby14_2A {tab : Layers (value 11130545)} (hb : CornerBands cby14_2A tab) :
    CornerDispatch cby14_2A tab :=
  .splitAB
    ⟨Dy14_2A, pos_band (by decide) (by decide) hb, pkgy14_2A, g0y14_2A, celly14_2A, var_y14_2A, verifiedy14_2A⟩
    ⟨Dy14_2B, pos_band (by decide) (by decide) hb, pkgy14_2B, g0y14_2B, celly14_2B, extray14_2B, latey14_2B, var_y14_2B, verifiedy14_2B⟩
    rfl 205 (show pkgy14_2B.outer.has (cby14_2A.stop+1) 44600000000 1 205 = true by decide +kernel)

private theorem var_m14_4A : CornerVariant cbm14_4A cellm14_4A 35 :=
  ⟨(capPos cellm14_4A (hcap:=35) (by decide)).symm ▸ sealm14_4A, ⟨2526651178691227780, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_4A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_m14_4B : CornerVariant cbm14_4A cellm14_4B 0 :=
  ⟨(capZero_eq (c:=cellm14_4B) (fun _ => rfl)).symm ▸ sealm14_4B, ⟨2526584573005979037, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellm14_4B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbm14_4A {tab : Layers (value 11130545)} (hb : CornerBands cbm14_4A tab) :
    CornerDispatch cbm14_4A tab :=
  .splitAB
    ⟨Dm14_4A, pos_band (by decide) (by decide) hb, pkgm14_4A, g0m14_4A, cellm14_4A, var_m14_4A, verifiedm14_4A⟩
    ⟨Dm14_4B, pos_band (by decide) (by decide) hb, pkgm14_4B, g0m14_4B, cellm14_4B, extram14_4B, latem14_4B, var_m14_4B, verifiedm14_4B⟩
    rfl 168 (show pkgm14_4B.outer.has (cbm14_4A.stop+1) 44600000000 1 168 = true by decide +kernel)

private theorem var_y15_3A : CornerVariant cby15_3A celly15_3A 35 :=
  ⟨(capPos celly15_3A (hcap:=35) (by decide)).symm ▸ sealy15_3A, ⟨2535937832285005790, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly15_3A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_y15_3B : CornerVariant cby15_3A celly15_3B 0 :=
  ⟨(capZero_eq (c:=celly15_3B) (fun _ => rfl)).symm ▸ sealy15_3B, ⟨2535976916297583627, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly15_3B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby15_3A {tab : Layers (value 11130545)} (hb : CornerBands cby15_3A tab) :
    CornerDispatch cby15_3A tab :=
  .splitAB
    ⟨Dy15_3A, pos_band (by decide) (by decide) hb, pkgy15_3A, g0y15_3A, celly15_3A, var_y15_3A, verifiedy15_3A⟩
    ⟨Dy15_3B, pos_band (by decide) (by decide) hb, pkgy15_3B, g0y15_3B, celly15_3B, extray15_3B, latey15_3B, var_y15_3B, verifiedy15_3B⟩
    rfl 186 (show pkgy15_3B.outer.has (cby15_3A.stop+1) 44600000000 1 186 = true by decide +kernel)

private theorem var_y15_5U : CornerVariant cby15_5U celly15_5U 0 :=
  ⟨(capZero_eq (c:=celly15_5U) (fun _ => rfl)).symm ▸ sealy15_5U, ⟨2514575660006412728, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨celly15_5U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cby15_5U {tab : Layers (value 11130545)} (hb : CornerBands cby15_5U tab) :
    CornerDispatch cby15_5U tab :=
  .plain ⟨Dy15_5U, pos_band (by decide) (by decide) hb, pkgy15_5U, g0y15_5U, celly15_5U, var_y15_5U, verifiedy15_5U⟩

private theorem var_z30A : CornerVariant cbz30A cellz30A 35 :=
  ⟨(capPos cellz30A (hcap:=35) (by decide)).symm ▸ sealz30A, ⟨2535921252609160455, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz30A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z30B : CornerVariant cbz30A cellz30B 0 :=
  ⟨(capZero_eq (c:=cellz30B) (fun _ => rfl)).symm ▸ sealz30B, ⟨2536051649724462579, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz30B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz30A {tab : Layers (value 11130545)} (hb : CornerBands cbz30A tab) :
    CornerDispatch cbz30A tab :=
  .splitAB
    ⟨Dz30A, pos_band (by decide) (by decide) hb, pkgz30A, g0z30A, cellz30A, var_z30A, verifiedz30A⟩
    ⟨Dz30B, pos_band (by decide) (by decide) hb, pkgz30B, g0z30B, cellz30B, extraz30B, latez30B, var_z30B, verifiedz30B⟩
    rfl 186 (show pkgz30B.outer.has (cbz30A.stop+1) 44600000000 1 186 = true by decide +kernel)

private theorem var_z60A : CornerVariant cbz60A cellz60A 35 :=
  ⟨(capPos cellz60A (hcap:=35) (by decide)).symm ▸ sealz60A, ⟨2526742543859005086, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz60A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z60B : CornerVariant cbz60A cellz60B 0 :=
  ⟨(capZero_eq (c:=cellz60B) (fun _ => rfl)).symm ▸ sealz60B, ⟨2526711501766462869, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz60B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz60A {tab : Layers (value 11130545)} (hb : CornerBands cbz60A tab) :
    CornerDispatch cbz60A tab :=
  .splitAB
    ⟨Dz60A, pos_band (by decide) (by decide) hb, pkgz60A, g0z60A, cellz60A, var_z60A, verifiedz60A⟩
    ⟨Dz60B, pos_band (by decide) (by decide) hb, pkgz60B, g0z60B, cellz60B, extraz60B, latez60B, var_z60B, verifiedz60B⟩
    rfl 167 (show pkgz60B.outer.has (cbz60A.stop+1) 44600000000 1 167 = true by decide +kernel)

private theorem var_z40U : CornerVariant cbz40U cellz40U 0 :=
  ⟨(capZero_eq (c:=cellz40U) (fun _ => rfl)).symm ▸ sealz40U, ⟨2514482486508281372, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz40U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z44U : CornerVariant cbz40U cellz44U 0 :=
  ⟨(capZero_eq (c:=cellz44U) (fun _ => rfl)).symm ▸ sealz44U, ⟨2513391505285447617, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz44U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz40U {tab : Layers (value 11130545)} (hb : CornerBands cbz40U tab) :
    CornerDispatch cbz40U tab :=
  .splitP 4710000 (by decide) (pos_band (by decide) (by decide) hb)
    (fun hL => .plain ⟨Dz40U, hL, pkgz40U, g0z40U, cellz40U, var_z40U, verifiedz40U⟩)
    (fun hR => .plain ⟨Dz44U, hR, pkgz44U, g0z44U, cellz44U, var_z44U, verifiedz44U⟩)

private theorem var_z10U : CornerVariant cbz10U cellz10U 0 :=
  ⟨(capZero_eq (c:=cellz10U) (fun _ => rfl)).symm ▸ sealz10U, ⟨2547144550097337065, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz10U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz10U {tab : Layers (value 11130545)} (hb : CornerBands cbz10U tab) :
    CornerDispatch cbz10U tab :=
  .plain ⟨Dz10U, pos_band (by decide) (by decide) hb, pkgz10U, g0z10U, cellz10U, var_z10U, verifiedz10U⟩

private theorem var_z20A : CornerVariant cbz20A cellz20A 35 :=
  ⟨(capPos cellz20A (hcap:=35) (by decide)).symm ▸ sealz20A, ⟨2540384416577174432, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz20A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z20B : CornerVariant cbz20A cellz20B 0 :=
  ⟨(capZero_eq (c:=cellz20B) (fun _ => rfl)).symm ▸ sealz20B, ⟨2540936827374772316, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz20B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz20A {tab : Layers (value 11130545)} (hb : CornerBands cbz20A tab) :
    CornerDispatch cbz20A tab :=
  .splitAB
    ⟨Dz20A, pos_band (by decide) (by decide) hb, pkgz20A, g0z20A, cellz20A, var_z20A, verifiedz20A⟩
    ⟨Dz20B, pos_band (by decide) (by decide) hb, pkgz20B, g0z20B, cellz20B, extraz20B, latez20B, var_z20B, verifiedz20B⟩
    rfl 203 (show pkgz20B.outer.has (cbz20A.stop+1) 44600000000 1 203 = true by decide +kernel)

private theorem var_z00U : CornerVariant cbz00U cellz00U 0 :=
  ⟨(capZero_eq (c:=cellz00U) (fun _ => rfl)).symm ▸ sealz00U, ⟨2548282486583822906, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz00U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz00U {tab : Layers (value 11130545)} (hb : CornerBands cbz00U tab) :
    CornerDispatch cbz00U tab :=
  .plain ⟨Dz00U, pos_band (by decide) (by decide) hb, pkgz00U, g0z00U, cellz00U, var_z00U, verifiedz00U⟩

private theorem var_z31A : CornerVariant cbz31A cellz31A 35 :=
  ⟨(capPos cellz31A (hcap:=35) (by decide)).symm ▸ sealz31A, ⟨2535869295904313267, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz31A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z31B : CornerVariant cbz31A cellz31B 0 :=
  ⟨(capZero_eq (c:=cellz31B) (fun _ => rfl)).symm ▸ sealz31B, ⟨2535748969964778785, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz31B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz31A {tab : Layers (value 11130545)} (hb : CornerBands cbz31A tab) :
    CornerDispatch cbz31A tab :=
  .splitAB
    ⟨Dz31A, pos_band (by decide) (by decide) hb, pkgz31A, g0z31A, cellz31A, var_z31A, verifiedz31A⟩
    ⟨Dz31B, pos_band (by decide) (by decide) hb, pkgz31B, g0z31B, cellz31B, extraz31B, latez31B, var_z31B, verifiedz31B⟩
    rfl 185 (show pkgz31B.outer.has (cbz31A.stop+1) 44600000000 1 185 = true by decide +kernel)

private theorem var_z61A : CornerVariant cbz61A cellz61A 35 :=
  ⟨(capPos cellz61A (hcap:=35) (by decide)).symm ▸ sealz61A, ⟨2526587171684380418, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz61A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z61B : CornerVariant cbz61A cellz61B 0 :=
  ⟨(capZero_eq (c:=cellz61B) (fun _ => rfl)).symm ▸ sealz61B, ⟨2526575018999590331, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz61B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz61A {tab : Layers (value 11130545)} (hb : CornerBands cbz61A tab) :
    CornerDispatch cbz61A tab :=
  .splitAB
    ⟨Dz61A, pos_band (by decide) (by decide) hb, pkgz61A, g0z61A, cellz61A, var_z61A, verifiedz61A⟩
    ⟨Dz61B, pos_band (by decide) (by decide) hb, pkgz61B, g0z61B, cellz61B, extraz61B, latez61B, var_z61B, verifiedz61B⟩
    rfl 166 (show pkgz61B.outer.has (cbz61A.stop+1) 44600000000 1 166 = true by decide +kernel)

private theorem var_z41U : CornerVariant cbz41U cellz41U 0 :=
  ⟨(capZero_eq (c:=cellz41U) (fun _ => rfl)).symm ▸ sealz41U, ⟨2514346666986194662, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz41U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z43U : CornerVariant cbz41U cellz43U 0 :=
  ⟨(capZero_eq (c:=cellz43U) (fun _ => rfl)).symm ▸ sealz43U, ⟨2513923351605302223, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz43U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz41U {tab : Layers (value 11130545)} (hb : CornerBands cbz41U tab) :
    CornerDispatch cbz41U tab :=
  .splitP 4710000 (by decide) (pos_band (by decide) (by decide) hb)
    (fun hL => .plain ⟨Dz41U, hL, pkgz41U, g0z41U, cellz41U, var_z41U, verifiedz41U⟩)
    (fun hR => .plain ⟨Dz43U, hR, pkgz43U, g0z43U, cellz43U, var_z43U, verifiedz43U⟩)

private theorem var_z32A : CornerVariant cbz32A cellz32A 35 :=
  ⟨(capPos cellz32A (hcap:=35) (by decide)).symm ▸ sealz32A, ⟨2535286122856307214, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz32A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z32B : CornerVariant cbz32A cellz32B 0 :=
  ⟨(capZero_eq (c:=cellz32B) (fun _ => rfl)).symm ▸ sealz32B, ⟨2535408159805217605, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz32B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz32A {tab : Layers (value 11130545)} (hb : CornerBands cbz32A tab) :
    CornerDispatch cbz32A tab :=
  .splitAB
    ⟨Dz32A, pos_band (by decide) (by decide) hb, pkgz32A, g0z32A, cellz32A, var_z32A, verifiedz32A⟩
    ⟨Dz32B, pos_band (by decide) (by decide) hb, pkgz32B, g0z32B, cellz32B, extraz32B, latez32B, var_z32B, verifiedz32B⟩
    rfl 184 (show pkgz32B.outer.has (cbz32A.stop+1) 44600000000 1 184 = true by decide +kernel)

private theorem var_z62A : CornerVariant cbz62A cellz62A 35 :=
  ⟨(capPos cellz62A (hcap:=35) (by decide)).symm ▸ sealz62A, ⟨2526280507349804608, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz62A.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem var_z62B : CornerVariant cbz62A cellz62B 0 :=
  ⟨(capZero_eq (c:=cellz62B) (fun _ => rfl)).symm ▸ sealz62B, ⟨2526165724874493321, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz62B.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz62A {tab : Layers (value 11130545)} (hb : CornerBands cbz62A tab) :
    CornerDispatch cbz62A tab :=
  .splitAB
    ⟨Dz62A, pos_band (by decide) (by decide) hb, pkgz62A, g0z62A, cellz62A, var_z62A, verifiedz62A⟩
    ⟨Dz62B, pos_band (by decide) (by decide) hb, pkgz62B, g0z62B, cellz62B, extraz62B, latez62B, var_z62B, verifiedz62B⟩
    rfl 166 (show pkgz62B.outer.has (cbz62A.stop+1) 44600000000 1 166 = true by decide +kernel)

private theorem var_z42U : CornerVariant cbz42U cellz42U 0 :=
  ⟨(capZero_eq (c:=cellz42U) (fun _ => rfl)).symm ▸ sealz42U, ⟨2513965722335994875, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz42U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz42U {tab : Layers (value 11130545)} (hb : CornerBands cbz42U tab) :
    CornerDispatch cbz42U tab :=
  .plain ⟨Dz42U, pos_band (by decide) (by decide) hb, pkgz42U, g0z42U, cellz42U, var_z42U, verifiedz42U⟩

private theorem var_z21U : CornerVariant cbz21U cellz21U 0 :=
  ⟨(capZero_eq (c:=cellz21U) (fun _ => rfl)).symm ▸ sealz21U, ⟨2540514096124703695, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz21U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz21U {tab : Layers (value 11130545)} (hb : CornerBands cbz21U tab) :
    CornerDispatch cbz21U tab :=
  .plain ⟨Dz21U, pos_band (by decide) (by decide) hb, pkgz21U, g0z21U, cellz21U, var_z21U, verifiedz21U⟩

private theorem var_z11U : CornerVariant cbz11U cellz11U 0 :=
  ⟨(capZero_eq (c:=cellz11U) (fun _ => rfl)).symm ▸ sealz11U, ⟨2546603892860539364, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz11U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz11U {tab : Layers (value 11130545)} (hb : CornerBands cbz11U tab) :
    CornerDispatch cbz11U tab :=
  .plain ⟨Dz11U, pos_band (by decide) (by decide) hb, pkgz11U, g0z11U, cellz11U, var_z11U, verifiedz11U⟩

private theorem var_z63U : CornerVariant cbz63U cellz63U 0 :=
  ⟨(capZero_eq (c:=cellz63U) (fun _ => rfl)).symm ▸ sealz63U, ⟨2520543343359355605, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz63U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz63U {tab : Layers (value 11130545)} (hb : CornerBands cbz63U tab) :
    CornerDispatch cbz63U tab :=
  .plain ⟨Dz63U, pos_band (by decide) (by decide) hb, pkgz63U, g0z63U, cellz63U, var_z63U, verifiedz63U⟩

private theorem var_z33U : CornerVariant cbz33U cellz33U 0 :=
  ⟨(capZero_eq (c:=cellz33U) (fun _ => rfl)).symm ▸ sealz33U, ⟨2527499417672292880, by decide +kernel, by decide +kernel⟩, by decide, rfl, rfl,
   by constructor <;> decide +kernel,
   ⟨balancePeak, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel, weightPeak⟩,
   ⟨cellz33U.core.sheet.n, by decide +kernel⟩, ⟨rfl, rfl, rfl, by decide +kernel⟩, by decide +kernel, sharedTax⟩

private theorem disp_cbz33U {tab : Layers (value 11130545)} (hb : CornerBands cbz33U tab) :
    CornerDispatch cbz33U tab :=
  .plain ⟨Dz33U, pos_band (by decide) (by decide) hb, pkgz33U, g0z33U, cellz33U, var_z33U, verifiedz33U⟩

theorem corner_dispatch {tab : Layers (value 11130545)} :
    ∀ {i : Bin}, i ∈ cb0 :: cornerLane → CornerBands i tab → CornerDispatch i tab := by
  intro i hi hb
  have all : ∀ j ∈ cb0 :: cornerLane, CornerBands j tab → CornerDispatch j tab :=
    prependDisp (i := cb0) disp_cb0 <|
    prependDisp (i := cb1) disp_cb1 <|
    prependDisp (i := cb2) disp_cb2 <|
    prependDisp (i := cb3) disp_cb3 <|
    prependDisp (i := cb4) disp_cb4 <|
    prependDisp (i := cb5) disp_cb5 <|
    prependDisp (i := cb6) disp_cb6 <|
    prependDisp (i := cb7) disp_cb7 <|
    prependDisp (i := cb8) disp_cb8 <|
    prependDisp (i := cb9) disp_cb9 <|
    prependDisp (i := cb10) disp_cb10 <|
    prependDisp (i := cb11) disp_cb11 <|
    prependDisp (i := cb12) disp_cb12 <|
    prependDisp (i := cb13) disp_cb13 <|
    prependDisp (i := cb14) disp_cb14 <|
    prependDisp (i := cb15) disp_cb15 <|
    prependDisp (i := cb16) disp_cb16 <|
    prependDisp (i := cby0U) disp_cby0U <|
    prependDisp (i := cby1U) disp_cby1U <|
    prependDisp (i := cby2A) disp_cby2A <|
    prependDisp (i := cby3_0U) disp_cby3_0U <|
    prependDisp (i := cby3_2A) disp_cby3_2A <|
    prependDisp (i := cby4_0A) disp_cby4_0A <|
    prependDisp (i := cby4_1A) disp_cby4_1A <|
    prependDisp (i := cby4_2A) disp_cby4_2A <|
    prependDisp (i := cby4_3A) disp_cby4_3A <|
    prependDisp (i := cbm4_4A) disp_cbm4_4A <|
    prependDisp (i := cby4_5U) disp_cby4_5U <|
    prependDisp (i := cby5_0A) disp_cby5_0A <|
    prependDisp (i := cby5_1A) disp_cby5_1A <|
    prependDisp (i := cby6_0A) disp_cby6_0A <|
    prependDisp (i := cby6_1A) disp_cby6_1A <|
    prependDisp (i := cby6_2A) disp_cby6_2A <|
    prependDisp (i := cbm6_3A) disp_cbm6_3A <|
    prependDisp (i := cby7_0A) disp_cby7_0A <|
    prependDisp (i := cby7_1A) disp_cby7_1A <|
    prependDisp (i := cby7_2A) disp_cby7_2A <|
    prependDisp (i := cby8_0A) disp_cby8_0A <|
    prependDisp (i := cby8_1A) disp_cby8_1A <|
    prependDisp (i := cby8_2A) disp_cby8_2A <|
    prependDisp (i := cbl8_4A) disp_cbl8_4A <|
    prependDisp (i := cby9_1A) disp_cby9_1A <|
    prependDisp (i := cby9_2A) disp_cby9_2A <|
    prependDisp (i := cby9_3A) disp_cby9_3A <|
    prependDisp (i := cbm9_0A) disp_cbm9_0A <|
    prependDisp (i := cby9_5U) disp_cby9_5U <|
    prependDisp (i := cby10_1A) disp_cby10_1A <|
    prependDisp (i := cby11_1A) disp_cby11_1A <|
    prependDisp (i := cbm11_3A) disp_cbm11_3A <|
    prependDisp (i := cbm11_2A) disp_cbm11_2A <|
    prependDisp (i := cbm11_4A) disp_cbm11_4A <|
    prependDisp (i := cby12_1A) disp_cby12_1A <|
    prependDisp (i := cby12_5U) disp_cby12_5U <|
    prependDisp (i := cbm12_0U) disp_cbm12_0U <|
    prependDisp (i := cby13_1A) disp_cby13_1A <|
    prependDisp (i := cby13_3A) disp_cby13_3A <|
    prependDisp (i := cbm14_3A) disp_cbm14_3A <|
    prependDisp (i := cbm14_1A) disp_cbm14_1A <|
    prependDisp (i := cby14_2A) disp_cby14_2A <|
    prependDisp (i := cbm14_4A) disp_cbm14_4A <|
    prependDisp (i := cby15_3A) disp_cby15_3A <|
    prependDisp (i := cby15_5U) disp_cby15_5U <|
    prependDisp (i := cbz30A) disp_cbz30A <|
    prependDisp (i := cbz60A) disp_cbz60A <|
    prependDisp (i := cbz40U) disp_cbz40U <|
    prependDisp (i := cbz10U) disp_cbz10U <|
    prependDisp (i := cbz20A) disp_cbz20A <|
    prependDisp (i := cbz00U) disp_cbz00U <|
    prependDisp (i := cbz31A) disp_cbz31A <|
    prependDisp (i := cbz61A) disp_cbz61A <|
    prependDisp (i := cbz41U) disp_cbz41U <|
    prependDisp (i := cbz32A) disp_cbz32A <|
    prependDisp (i := cbz62A) disp_cbz62A <|
    prependDisp (i := cbz42U) disp_cbz42U <|
    prependDisp (i := cbz21U) disp_cbz21U <|
    prependDisp (i := cbz11U) disp_cbz11U <|
    prependDisp (i := cbz63U) disp_cbz63U <|
    prependDisp (i := cbz33U) disp_cbz33U <|
    fun _ h _ => by simp at h
  exact all i hi hb

end Iris71.Certificate.Corridor.Auction.Peak
end
