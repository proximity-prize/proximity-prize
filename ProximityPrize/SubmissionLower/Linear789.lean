import ProximityPrize.SubmissionLower.LowRows107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die11113(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) Dp)
private theorem die1123(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) Dp)
private theorem die223(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) Dp)
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "D000000" x:max => pd 0 (D00000 x)
local notation "D000001" x:max => pd 0 (D00001 x)
local notation "D000002" x:max => pd 0 (D00002 x)
local notation "D000003" x:max => pd 0 (D00003 x)
local notation "D000011" x:max => pd 0 (D00011 x)
local notation "D000012" x:max => pd 0 (D00012 x)
local notation "D000013" x:max => pd 0 (D00013 x)
local notation "D000022" x:max => pd 0 (D00022 x)
local notation "D000023" x:max => pd 0 (D00023 x)
local notation "D000033" x:max => pd 0 (D00033 x)
local notation "D000111" x:max => pd 0 (D00111 x)
local notation "D000112" x:max => pd 0 (D00112 x)
local notation "D000113" x:max => pd 0 (D00113 x)
local notation "D000122" x:max => pd 0 (D00122 x)
local notation "D000123" x:max => pd 0 (D00123 x)
local notation "D000222" x:max => pd 0 (D00222 x)
local notation "D001111" x:max => pd 0 (D01111 x)
local notation "D001112" x:max => pd 0 (D01112 x)
local notation "D001113" x:max => pd 0 (D01113 x)
local notation "D001122" x:max => pd 0 (D01122 x)
local notation "D011111" x:max => pd 0 (D11111 x)
local notation "D011112" x:max => pd 0 (D11112 x)
local notation "D111111" x:max => pd 1 (D11111 x)
local notation "D0000000" x:max => pd 0 (D000000 x)
local notation "D0000001" x:max => pd 0 (D000001 x)
local notation "D0000002" x:max => pd 0 (D000002 x)
local notation "D0000003" x:max => pd 0 (D000003 x)
local notation "D0000011" x:max => pd 0 (D000011 x)
local notation "D0000012" x:max => pd 0 (D000012 x)
local notation "D0000013" x:max => pd 0 (D000013 x)
local notation "D0000022" x:max => pd 0 (D000022 x)
local notation "D0000023" x:max => pd 0 (D000023 x)
local notation "D0000111" x:max => pd 0 (D000111 x)
local notation "D0000112" x:max => pd 0 (D000112 x)
local notation "D0000113" x:max => pd 0 (D000113 x)
local notation "D0000122" x:max => pd 0 (D000122 x)
local notation "D0000123" x:max => pd 0 (D000123 x)
local notation "D0000222" x:max => pd 0 (D000222 x)
local notation "D0001111" x:max => pd 0 (D001111 x)
local notation "D0001112" x:max => pd 0 (D001112 x)
local notation "D0001113" x:max => pd 0 (D001113 x)
local notation "D0001122" x:max => pd 0 (D001122 x)
local notation "D0011111" x:max => pd 0 (D011111 x)
local notation "D0011112" x:max => pd 0 (D011112 x)
local notation "D0111111" x:max => pd 0 (D111111 x)
local notation "D00000000" x:max => pd 0 (D0000000 x)
local notation "D00000001" x:max => pd 0 (D0000001 x)
local notation "D00000002" x:max => pd 0 (D0000002 x)
local notation "D00000003" x:max => pd 0 (D0000003 x)
local notation "D00000011" x:max => pd 0 (D0000011 x)
local notation "D00000012" x:max => pd 0 (D0000012 x)
local notation "D00000013" x:max => pd 0 (D0000013 x)
local notation "D00000022" x:max => pd 0 (D0000022 x)
local notation "D00000023" x:max => pd 0 (D0000023 x)
local notation "D00000111" x:max => pd 0 (D0000111 x)
local notation "D00000112" x:max => pd 0 (D0000112 x)
local notation "D00000113" x:max => pd 0 (D0000113 x)
local notation "D00000122" x:max => pd 0 (D0000122 x)
local notation "D00000123" x:max => pd 0 (D0000123 x)
local notation "D00000222" x:max => pd 0 (D0000222 x)
local notation "D00001111" x:max => pd 0 (D0001111 x)
local notation "D00001112" x:max => pd 0 (D0001112 x)
local notation "D00001113" x:max => pd 0 (D0001113 x)
local notation "D00001122" x:max => pd 0 (D0001122 x)
local notation "D00011111" x:max => pd 0 (D0011111 x)
local notation "D00011112" x:max => pd 0 (D0011112 x)
local notation "D00111111" x:max => pd 0 (D0111111 x)
local notation "D000000000" x:max => pd 0 (D00000000 x)
local notation "D000000001" x:max => pd 0 (D00000001 x)
local notation "D000000002" x:max => pd 0 (D00000002 x)
local notation "D000000003" x:max => pd 0 (D00000003 x)
local notation "D000000011" x:max => pd 0 (D00000011 x)
local notation "D000000012" x:max => pd 0 (D00000012 x)
local notation "D000000013" x:max => pd 0 (D00000013 x)
local notation "D000000022" x:max => pd 0 (D00000022 x)
local notation "D000000023" x:max => pd 0 (D00000023 x)
local notation "D000000111" x:max => pd 0 (D00000111 x)
local notation "D000000112" x:max => pd 0 (D00000112 x)
local notation "D000000113" x:max => pd 0 (D00000113 x)
local notation "D000000122" x:max => pd 0 (D00000122 x)
local notation "D000000123" x:max => pd 0 (D00000123 x)
local notation "D000000222" x:max => pd 0 (D00000222 x)
local notation "D000001111" x:max => pd 0 (D00001111 x)
local notation "D000001112" x:max => pd 0 (D00001112 x)
local notation "D000001113" x:max => pd 0 (D00001113 x)
local notation "D000001122" x:max => pd 0 (D00001122 x)
local notation "D000011111" x:max => pd 0 (D00011111 x)
local notation "D000011112" x:max => pd 0 (D00011112 x)
local notation "D000111111" x:max => pd 0 (D00111111 x)
local notation "D0000000000" x:max => pd 0 (D000000000 x)
local notation "D0000000001" x:max => pd 0 (D000000001 x)
local notation "D0000000002" x:max => pd 0 (D000000002 x)
local notation "D0000000003" x:max => pd 0 (D000000003 x)
local notation "D0000000011" x:max => pd 0 (D000000011 x)
local notation "D0000000012" x:max => pd 0 (D000000012 x)
local notation "D0000000013" x:max => pd 0 (D000000013 x)
local notation "D0000000022" x:max => pd 0 (D000000022 x)
local notation "D0000000023" x:max => pd 0 (D000000023 x)
local notation "D0000000111" x:max => pd 0 (D000000111 x)
local notation "D0000000112" x:max => pd 0 (D000000112 x)
local notation "D0000000113" x:max => pd 0 (D000000113 x)
local notation "D0000000122" x:max => pd 0 (D000000122 x)
local notation "D0000000123" x:max => pd 0 (D000000123 x)
local notation "D0000000222" x:max => pd 0 (D000000222 x)
local notation "D0000001111" x:max => pd 0 (D000001111 x)
local notation "D0000001112" x:max => pd 0 (D000001112 x)
local notation "D0000001113" x:max => pd 0 (D000001113 x)
local notation "D0000001122" x:max => pd 0 (D000001122 x)
local notation "D0000011111" x:max => pd 0 (D000011111 x)
local notation "D0000011112" x:max => pd 0 (D000011112 x)
local notation "D0000111111" x:max => pd 0 (D000111111 x)
local notation "D00000000000" x:max => pd 0 (D0000000000 x)
local notation "D00000000001" x:max => pd 0 (D0000000001 x)
local notation "D00000000002" x:max => pd 0 (D0000000002 x)
local notation "D00000000003" x:max => pd 0 (D0000000003 x)
local notation "D00000000011" x:max => pd 0 (D0000000011 x)
local notation "D00000000012" x:max => pd 0 (D0000000012 x)
local notation "D00000000013" x:max => pd 0 (D0000000013 x)
local notation "D00000000022" x:max => pd 0 (D0000000022 x)
local notation "D00000000023" x:max => pd 0 (D0000000023 x)
local notation "D00000000111" x:max => pd 0 (D0000000111 x)
local notation "D00000000112" x:max => pd 0 (D0000000112 x)
local notation "D00000000113" x:max => pd 0 (D0000000113 x)
local notation "D00000000122" x:max => pd 0 (D0000000122 x)
local notation "D00000000123" x:max => pd 0 (D0000000123 x)
local notation "D00000000222" x:max => pd 0 (D0000000222 x)
local notation "D00000001111" x:max => pd 0 (D0000001111 x)
local notation "D00000001112" x:max => pd 0 (D0000001112 x)
local notation "D00000001113" x:max => pd 0 (D0000001113 x)
local notation "D00000001122" x:max => pd 0 (D0000001122 x)
local notation "D00000011111" x:max => pd 0 (D0000011111 x)
local notation "D00000011112" x:max => pd 0 (D0000011112 x)
local notation "D00000111111" x:max => pd 0 (D0000111111 x)
local notation "P0" x:max => partial_local 0 x
local notation "P1" x:max => partial_local 1 x
local notation "P2" x:max => partial_local 2 x
local notation "P3" x:max => partial_local 3 x
local notation "P00" x:max => partial_local 0 (P0 x)
local notation "P01" x:max => partial_local 0 (P1 x)
local notation "P02" x:max => partial_local 0 (P2 x)
local notation "P03" x:max => partial_local 0 (P3 x)
local notation "P11" x:max => partial_local 1 (P1 x)
local notation "P12" x:max => partial_local 1 (P2 x)
local notation "P13" x:max => partial_local 1 (P3 x)
local notation "P22" x:max => partial_local 2 (P2 x)
local notation "P23" x:max => partial_local 2 (P3 x)
local notation "P33" x:max => partial_local 3 (P3 x)
local notation "P000" x:max => partial_local 0 (P00 x)
local notation "P001" x:max => partial_local 0 (P01 x)
local notation "P002" x:max => partial_local 0 (P02 x)
local notation "P003" x:max => partial_local 0 (P03 x)
local notation "P011" x:max => partial_local 0 (P11 x)
local notation "P012" x:max => partial_local 0 (P12 x)
local notation "P013" x:max => partial_local 0 (P13 x)
local notation "P022" x:max => partial_local 0 (P22 x)
local notation "P023" x:max => partial_local 0 (P23 x)
local notation "P033" x:max => partial_local 0 (P33 x)
local notation "P111" x:max => partial_local 1 (P11 x)
local notation "P112" x:max => partial_local 1 (P12 x)
local notation "P113" x:max => partial_local 1 (P13 x)
local notation "P122" x:max => partial_local 1 (P22 x)
local notation "P123" x:max => partial_local 1 (P23 x)
local notation "P133" x:max => partial_local 1 (P33 x)
local notation "P222" x:max => partial_local 2 (P22 x)
local notation "P223" x:max => partial_local 2 (P23 x)
local notation "P0000" x:max => partial_local 0 (P000 x)
local notation "P0001" x:max => partial_local 0 (P001 x)
local notation "P0002" x:max => partial_local 0 (P002 x)
local notation "P0003" x:max => partial_local 0 (P003 x)
local notation "P0011" x:max => partial_local 0 (P011 x)
local notation "P0012" x:max => partial_local 0 (P012 x)
local notation "P0013" x:max => partial_local 0 (P013 x)
local notation "P0022" x:max => partial_local 0 (P022 x)
local notation "P0023" x:max => partial_local 0 (P023 x)
local notation "P0033" x:max => partial_local 0 (P033 x)
local notation "P0111" x:max => partial_local 0 (P111 x)
local notation "P0112" x:max => partial_local 0 (P112 x)
local notation "P0113" x:max => partial_local 0 (P113 x)
local notation "P0122" x:max => partial_local 0 (P122 x)
local notation "P0123" x:max => partial_local 0 (P123 x)
local notation "P0133" x:max => partial_local 0 (P133 x)
local notation "P0222" x:max => partial_local 0 (P222 x)
local notation "P0223" x:max => partial_local 0 (P223 x)
local notation "P1111" x:max => partial_local 1 (P111 x)
local notation "P1112" x:max => partial_local 1 (P112 x)
local notation "P1113" x:max => partial_local 1 (P113 x)
local notation "P1122" x:max => partial_local 1 (P122 x)
local notation "P1123" x:max => partial_local 1 (P123 x)
local notation "P1222" x:max => partial_local 1 (P222 x)
local notation "P00000" x:max => partial_local 0 (P0000 x)
local notation "P00001" x:max => partial_local 0 (P0001 x)
local notation "P00002" x:max => partial_local 0 (P0002 x)
local notation "P00003" x:max => partial_local 0 (P0003 x)
local notation "P00011" x:max => partial_local 0 (P0011 x)
local notation "P00012" x:max => partial_local 0 (P0012 x)
local notation "P00013" x:max => partial_local 0 (P0013 x)
local notation "P00022" x:max => partial_local 0 (P0022 x)
local notation "P00023" x:max => partial_local 0 (P0023 x)
local notation "P00033" x:max => partial_local 0 (P0033 x)
local notation "P00111" x:max => partial_local 0 (P0111 x)
local notation "P00112" x:max => partial_local 0 (P0112 x)
local notation "P00113" x:max => partial_local 0 (P0113 x)
local notation "P00122" x:max => partial_local 0 (P0122 x)
local notation "P00123" x:max => partial_local 0 (P0123 x)
local notation "P00222" x:max => partial_local 0 (P0222 x)
local notation "P01111" x:max => partial_local 0 (P1111 x)
local notation "P01112" x:max => partial_local 0 (P1112 x)
local notation "P01113" x:max => partial_local 0 (P1113 x)
local notation "P11111" x:max => partial_local 1 (P1111 x)
local notation "P11112" x:max => partial_local 1 (P1112 x)
local notation "P000000" x:max => partial_local 0 (P00000 x)
local notation "P000001" x:max => partial_local 0 (P00001 x)
local notation "P000002" x:max => partial_local 0 (P00002 x)
local notation "P000003" x:max => partial_local 0 (P00003 x)
local notation "P000011" x:max => partial_local 0 (P00011 x)
local notation "P000012" x:max => partial_local 0 (P00012 x)
local notation "P000013" x:max => partial_local 0 (P00013 x)
local notation "P000022" x:max => partial_local 0 (P00022 x)
local notation "P000023" x:max => partial_local 0 (P00023 x)
local notation "P000033" x:max => partial_local 0 (P00033 x)
local notation "P000111" x:max => partial_local 0 (P00111 x)
local notation "P000112" x:max => partial_local 0 (P00112 x)
local notation "P000113" x:max => partial_local 0 (P00113 x)
local notation "P000122" x:max => partial_local 0 (P00122 x)
local notation "P000123" x:max => partial_local 0 (P00123 x)
local notation "P000222" x:max => partial_local 0 (P00222 x)
local notation "P001111" x:max => partial_local 0 (P01111 x)
local notation "P001112" x:max => partial_local 0 (P01112 x)
local notation "P001113" x:max => partial_local 0 (P01113 x)
local notation "P011111" x:max => partial_local 0 (P11111 x)
local notation "P011112" x:max => partial_local 0 (P11112 x)
local notation "P111111" x:max => partial_local 1 (P11111 x)
local notation "P0000000" x:max => partial_local 0 (P000000 x)
local notation "P0000001" x:max => partial_local 0 (P000001 x)
local notation "P0000002" x:max => partial_local 0 (P000002 x)
local notation "P0000003" x:max => partial_local 0 (P000003 x)
local notation "P0000011" x:max => partial_local 0 (P000011 x)
local notation "P0000012" x:max => partial_local 0 (P000012 x)
local notation "P0000013" x:max => partial_local 0 (P000013 x)
local notation "P0000022" x:max => partial_local 0 (P000022 x)
local notation "P0000023" x:max => partial_local 0 (P000023 x)
local notation "P0000111" x:max => partial_local 0 (P000111 x)
local notation "P0000112" x:max => partial_local 0 (P000112 x)
local notation "P0000113" x:max => partial_local 0 (P000113 x)
local notation "P0000122" x:max => partial_local 0 (P000122 x)
local notation "P0001111" x:max => partial_local 0 (P001111 x)
local notation "P0011111" x:max => partial_local 0 (P011111 x)
local notation "P00000000" x:max => partial_local 0 (P0000000 x)
local notation "P00000001" x:max => partial_local 0 (P0000001 x)
local notation "P00000002" x:max => partial_local 0 (P0000002 x)
local notation "P00000003" x:max => partial_local 0 (P0000003 x)
local notation "P00000011" x:max => partial_local 0 (P0000011 x)
local notation "P00000012" x:max => partial_local 0 (P0000012 x)
local notation "P00000013" x:max => partial_local 0 (P0000013 x)
local notation "P00000022" x:max => partial_local 0 (P0000022 x)
local notation "P00000023" x:max => partial_local 0 (P0000023 x)
local notation "P00000111" x:max => partial_local 0 (P0000111 x)
local notation "P00000112" x:max => partial_local 0 (P0000112 x)
local notation "P00000113" x:max => partial_local 0 (P0000113 x)
local notation "P00000122" x:max => partial_local 0 (P0000122 x)
local notation "P00001111" x:max => partial_local 0 (P0001111 x)
local notation "P00011111" x:max => partial_local 0 (P0011111 x)
local notation "P000000000" x:max => partial_local 0 (P00000000 x)
local notation "P000000001" x:max => partial_local 0 (P00000001 x)
local notation "P000000002" x:max => partial_local 0 (P00000002 x)
local notation "P000000003" x:max => partial_local 0 (P00000003 x)
local notation "P000000011" x:max => partial_local 0 (P00000011 x)
local notation "P000000012" x:max => partial_local 0 (P00000012 x)
local notation "P000000013" x:max => partial_local 0 (P00000013 x)
local notation "P000000022" x:max => partial_local 0 (P00000022 x)
local notation "P000000111" x:max => partial_local 0 (P00000111 x)
local notation "P000000112" x:max => partial_local 0 (P00000112 x)
local notation "P000001111" x:max => partial_local 0 (P00001111 x)
local notation "P0000000001" x:max => partial_local 0 (P000000001 x)
local notation "P0000000002" x:max => partial_local 0 (P000000002 x)
local notation "P0000000003" x:max => partial_local 0 (P000000003 x)
local notation "P0000000011" x:max => partial_local 0 (P000000011 x)
local notation "P0000000012" x:max => partial_local 0 (P000000012 x)
local notation "P0000000013" x:max => partial_local 0 (P000000013 x)
local notation "P0000000111" x:max => partial_local 0 (P000000111 x)
local notation "P00000000001" x:max => partial_local 0 (P0000000001 x)
local notation "P00000000002" x:max => partial_local 0 (P0000000002 x)
local notation "P00000000003" x:max => partial_local 0 (P0000000003 x)
local notation "P00000000011" x:max => partial_local 0 (P0000000011 x)
local notation "P00000000012" x:max => partial_local 0 (P0000000012 x)
local notation "P00000000111" x:max => partial_local 0 (P0000000111 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _
private theorem ex0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0 (T H)) =
  (1)*z^1*T (D0 H)+(1)*T (D1 H):=by
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D3 (T H)) =
  (1)*z^4*T (D0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D2 (T H)) =
  (1)*z^3*T (D0 H)+(6)*T (D3 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1 (T H)) =
  (1)*z^2*T (D0 H)+(-2)*T (D2 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00 (T H)) =
  (1)*z^2*T (D00 H)+(2)*z^1*T (D01 H) +
  (1)*T (D11 H):=by
 rw[ex0 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex03(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D03 (T H)) =
  (1)*z^5*T (D00 H)+(1)*z^4*T (D01 H):=by
 rw[ex3 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex33(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D33 (T H)) =
  (1)*z^8*T (D00 H):=by
 rw[ex3 α β hi ht]
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex02(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D02 (T H)) =
  (1)*z^4*T (D00 H)+(1)*z^3*T (D01 H) +
  (6)*z^1*T (D03 H)+(6)*T (D13 H):=by
 rw[ex2 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex23(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D23 (T H)) =
  (1)*z^7*T (D00 H)+(6)*z^4*T (D03 H):=by
 rw[ex3 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex22(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D22 (T H)) =
  (1)*z^6*T (D00 H)+(12)*z^3*T (D03 H):=by
 rw[ex2 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex01(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01 (T H)) =
  (1)*z^3*T (D00 H)+(1)*z^2*T (D01 H) +
  (-2)*z^1*T (D02 H)+(-2)*T (D12 H):=by
 rw[ex1 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex13(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D13 (T H)) =
  (1)*z^6*T (D00 H)+(-2)*z^4*T (D02 H):=by
 rw[ex3 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex12(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D12 (T H)) =
  (1)*z^5*T (D00 H)+(-2)*z^3*T (D02 H) +
  (6)*z^2*T (D03 H)+(-12)*T (D23 H):=by
 rw[ex2 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex11(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11 (T H)) =
  (1)*z^4*T (D00 H)+(-4)*z^2*T (D02 H) +
  (4)*T (D22 H):=by
 rw[ex1 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex000(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000 (T H)) =
  (1)*z^3*T (D000 H)+(3)*z^2*T (D001 H) +
  (3)*z^1*T (D011 H)+(1)*T (D111 H):=by
 rw[ex00 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D003 (T H)) =
  (1)*z^6*T (D000 H)+(2)*z^5*T (D001 H) +
  (1)*z^4*T (D011 H):=by
 rw[ex03 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D033 (T H)) =
  (1)*z^9*T (D000 H)+(1)*z^8*T (D001 H):=by
 rw[ex33 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D002 (T H)) =
  (1)*z^5*T (D000 H)+(2)*z^4*T (D001 H) +
  (1)*z^3*T (D011 H)+(6)*z^2*T (D003 H) +
  (12)*z^1*T (D013 H)+(6)*T (D113 H):=by
 rw[ex02 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D023 (T H)) =
  (1)*z^8*T (D000 H)+(1)*z^7*T (D001 H) +
  (6)*z^5*T (D003 H)+(6)*z^4*T (D013 H):=by
 rw[ex23 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex022(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D022 (T H)) =
  (1)*z^7*T (D000 H)+(1)*z^6*T (D001 H) +
  (12)*z^4*T (D003 H)+(12)*z^3*T (D013 H):=by
 rw[ex22 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex223(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D223 (T H)) =
  (1)*z^10*T (D000 H)+(12)*z^7*T (D003 H):=by
 rw[ex23 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D222 (T H)) =
  (1)*z^9*T (D000 H)+(18)*z^6*T (D003 H):=by
 rw[ex22 α β hi ht]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,ht]
 all_goals ring1
private theorem ex001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001 (T H)) =
  (1)*z^4*T (D000 H)+(2)*z^3*T (D001 H) +
  (1)*z^2*T (D011 H)+(-2)*z^2*T (D002 H) +
  (-4)*z^1*T (D012 H)+(-2)*T (D112 H):=by
 rw[ex01 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D013 (T H)) =
  (1)*z^7*T (D000 H)+(1)*z^6*T (D001 H) +
  (-2)*z^5*T (D002 H)+(-2)*z^4*T (D012 H):=by
 rw[ex13 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex133(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D133 (T H)) =
  (1)*z^10*T (D000 H)+(-2)*z^8*T (D002 H):=by
 rw[ex33 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex012(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D012 (T H)) =
  (1)*z^6*T (D000 H)+(1)*z^5*T (D001 H) +
  (-2)*z^4*T (D002 H)+(-2)*z^3*T (D012 H) +
  (6)*z^3*T (D003 H)+(6)*z^2*T (D013 H) +
  (-12)*z^1*T (D023 H)+(-12)*T (D123 H):=by
 rw[ex12 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D123 (T H)) =
  (1)*z^9*T (D000 H)+(-2)*z^7*T (D002 H) +
  (6)*z^6*T (D003 H)+(-12)*z^4*T (D023 H):=by
 rw[ex23 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D122 (T H)) =
  (1)*z^8*T (D000 H)+(-2)*z^6*T (D002 H) +
  (12)*z^5*T (D003 H)+(-24)*z^3*T (D023 H):=by
 rw[ex22 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D011 (T H)) =
  (1)*z^5*T (D000 H)+(1)*z^4*T (D001 H) +
  (-4)*z^3*T (D002 H)+(-4)*z^2*T (D012 H) +
  (4)*z^1*T (D022 H)+(4)*T (D122 H):=by
 rw[ex11 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D113 (T H)) =
  (1)*z^8*T (D000 H)+(-4)*z^6*T (D002 H) +
  (4)*z^4*T (D022 H):=by
 rw[ex13 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D112 (T H)) =
  (1)*z^7*T (D000 H)+(-4)*z^5*T (D002 H) +
  (4)*z^3*T (D022 H)+(6)*z^4*T (D003 H) +
  (-24)*z^2*T (D023 H):=by
 rw[ex12 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D111 (T H)) =
  (1)*z^6*T (D000 H)+(-6)*z^4*T (D002 H) +
  (12)*z^2*T (D022 H)+(-8)*T (D222 H):=by
 rw[ex11 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0000(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000 (T H)) =
  (1)*z^4*T (D0000 H)+(4)*z^3*T (D0001 H) +
  (6)*z^2*T (D0011 H)+(4)*z^1*T (D0111 H) +
  (1)*T (D1111 H):=by
 rw[ex000 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0003 (T H)) =
  (1)*z^7*T (D0000 H)+(3)*z^6*T (D0001 H) +
  (3)*z^5*T (D0011 H)+(1)*z^4*T (D0111 H):=by
 rw[ex003 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0033 (T H)) =
  (1)*z^10*T (D0000 H)+(2)*z^9*T (D0001 H) +
  (1)*z^8*T (D0011 H):=by
 rw[ex033 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0002 (T H)) =
  (1)*z^6*T (D0000 H)+(3)*z^5*T (D0001 H) +
  (3)*z^4*T (D0011 H)+(1)*z^3*T (D0111 H) +
  (6)*z^3*T (D0003 H)+(18)*z^2*T (D0013 H) +
  (18)*z^1*T (D0113 H)+(6)*T (D1113 H):=by
 rw[ex002 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0023 (T H)) =
  (1)*z^9*T (D0000 H)+(2)*z^8*T (D0001 H) +
  (1)*z^7*T (D0011 H)+(6)*z^6*T (D0003 H) +
  (12)*z^5*T (D0013 H)+(6)*z^4*T (D0113 H):=by
 rw[ex023 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0022(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0022 (T H)) =
  (1)*z^8*T (D0000 H)+(2)*z^7*T (D0001 H) +
  (1)*z^6*T (D0011 H)+(12)*z^5*T (D0003 H) +
  (24)*z^4*T (D0013 H)+(12)*z^3*T (D0113 H):=by
 rw[ex022 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0223(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0223 (T H)) =
  (1)*z^11*T (D0000 H)+(1)*z^10*T (D0001 H) +
  (12)*z^8*T (D0003 H)+(12)*z^7*T (D0013 H):=by
 rw[ex223 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0222 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (18)*z^7*T (D0003 H)+(18)*z^6*T (D0013 H):=by
 rw[ex222 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0001 (T H)) =
  (1)*z^5*T (D0000 H)+(3)*z^4*T (D0001 H) +
  (3)*z^3*T (D0011 H)+(1)*z^2*T (D0111 H) +
  (-2)*z^3*T (D0002 H)+(-6)*z^2*T (D0012 H) +
  (-6)*z^1*T (D0112 H)+(-2)*T (D1112 H):=by
 rw[ex001 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0013 (T H)) =
  (1)*z^8*T (D0000 H)+(2)*z^7*T (D0001 H) +
  (1)*z^6*T (D0011 H)+(-2)*z^6*T (D0002 H) +
  (-4)*z^5*T (D0012 H)+(-2)*z^4*T (D0112 H):=by
 rw[ex013 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0133(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0133 (T H)) =
  (1)*z^11*T (D0000 H)+(1)*z^10*T (D0001 H) +
  (-2)*z^9*T (D0002 H)+(-2)*z^8*T (D0012 H):=by
 rw[ex133 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0012(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0012 (T H)) =
  (1)*z^7*T (D0000 H)+(2)*z^6*T (D0001 H) +
  (1)*z^5*T (D0011 H)+(-2)*z^5*T (D0002 H) +
  (-4)*z^4*T (D0012 H)+(-2)*z^3*T (D0112 H) +
  (6)*z^4*T (D0003 H)+(12)*z^3*T (D0013 H) +
  (6)*z^2*T (D0113 H)+(-12)*z^2*T (D0023 H) +
  (-24)*z^1*T (D0123 H):=by
 rw[ex012 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex0123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0123 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (-2)*z^8*T (D0002 H)+(-2)*z^7*T (D0012 H) +
  (6)*z^7*T (D0003 H)+(6)*z^6*T (D0013 H) +
  (-12)*z^5*T (D0023 H)+(-12)*z^4*T (D0123 H):=by
 rw[ex123 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0122 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-2)*z^7*T (D0002 H)+(-2)*z^6*T (D0012 H) +
  (12)*z^6*T (D0003 H)+(12)*z^5*T (D0013 H) +
  (-24)*z^4*T (D0023 H)+(-24)*z^3*T (D0123 H):=by
 rw[ex122 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1222 (T H)) =
  (1)*z^11*T (D0000 H)+(-2)*z^9*T (D0002 H) +
  (18)*z^8*T (D0003 H)+(-36)*z^6*T (D0023 H):=by
 rw[ex222 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0011 (T H)) =
  (1)*z^6*T (D0000 H)+(2)*z^5*T (D0001 H) +
  (1)*z^4*T (D0011 H)+(-4)*z^4*T (D0002 H) +
  (-8)*z^3*T (D0012 H)+(-4)*z^2*T (D0112 H) +
  (4)*z^2*T (D0022 H)+(8)*z^1*T (D0122 H) +
  (4)*T (D1122 H):=by
 rw[ex011 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0113 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-4)*z^7*T (D0002 H)+(-4)*z^6*T (D0012 H) +
  (4)*z^5*T (D0022 H)+(4)*z^4*T (D0122 H):=by
 rw[ex113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex0112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0112 (T H)) =
  (1)*z^8*T (D0000 H)+(1)*z^7*T (D0001 H) +
  (-4)*z^6*T (D0002 H)+(-4)*z^5*T (D0012 H) +
  (4)*z^4*T (D0022 H)+(4)*z^3*T (D0122 H) +
  (6)*z^5*T (D0003 H)+(6)*z^4*T (D0013 H) +
  (-24)*z^3*T (D0023 H)+(-24)*z^2*T (D0123 H):=by
 rw[ex112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1123 (T H)) =
  (1)*z^11*T (D0000 H)+(-4)*z^9*T (D0002 H) +
  (4)*z^7*T (D0022 H)+(6)*z^8*T (D0003 H) +
  (-24)*z^6*T (D0023 H):=by
 rw[ex123 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex1122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1122 (T H)) =
  (1)*z^10*T (D0000 H)+(-4)*z^8*T (D0002 H) +
  (4)*z^6*T (D0022 H)+(12)*z^7*T (D0003 H) +
  (-48)*z^5*T (D0023 H):=by
 rw[ex122 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex0111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0111 (T H)) =
  (1)*z^7*T (D0000 H)+(1)*z^6*T (D0001 H) +
  (-6)*z^5*T (D0002 H)+(-6)*z^4*T (D0012 H) +
  (12)*z^3*T (D0022 H)+(12)*z^2*T (D0122 H) +
  (-8)*z^1*T (D0222 H):=by
 rw[ex111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex1113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1113 (T H)) =
  (1)*z^10*T (D0000 H)+(-6)*z^8*T (D0002 H) +
  (12)*z^6*T (D0022 H)+(-8)*z^4*T (D0222 H):=by
 rw[ex113 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex1112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1112 (T H)) =
  (1)*z^9*T (D0000 H)+(-6)*z^7*T (D0002 H) +
  (12)*z^5*T (D0022 H)+(-8)*z^3*T (D0222 H) +
  (6)*z^6*T (D0003 H)+(-36)*z^4*T (D0023 H):=by
 rw[ex112 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem ex1111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1111 (T H)) =
  (1)*z^8*T (D0000 H)+(-8)*z^6*T (D0002 H) +
  (24)*z^4*T (D0022 H)+(-32)*z^2*T (D0222 H):=by
 rw[ex111 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem nm7P(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000 (T H)) =
  (1)*z^5*T (D00000 H)+(5)*z^4*T (D00001 H) +
  (10)*z^3*T (D00011 H)+(10)*z^2*T (D00111 H) +
  (5)*z^1*T (D01111 H)+(1)*T (D11111 H):=by
 rw[ex0000 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00003(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00003 (T H)) =
  (1)*z^8*T (D00000 H)+(4)*z^7*T (D00001 H) +
  (6)*z^6*T (D00011 H)+(4)*z^5*T (D00111 H) +
  (1)*z^4*T (D01111 H):=by
 rw[ex0003 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00033(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00033 (T H)) =
  (1)*z^11*T (D00000 H)+(3)*z^10*T (D00001 H) +
  (3)*z^9*T (D00011 H)+(1)*z^8*T (D00111 H):=by
 rw[ex0033 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00002(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00002 (T H)) =
  (1)*z^7*T (D00000 H)+(4)*z^6*T (D00001 H) +
  (6)*z^5*T (D00011 H)+(4)*z^4*T (D00111 H) +
  (1)*z^3*T (D01111 H)+(6)*z^4*T (D00003 H) +
  (24)*z^3*T (D00013 H)+(36)*z^2*T (D00113 H) +
  (24)*z^1*T (D01113 H):=by
 rw[ex0002 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem ex00023(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00023 (T H)) =
  (1)*z^10*T (D00000 H)+(3)*z^9*T (D00001 H) +
  (3)*z^8*T (D00011 H)+(1)*z^7*T (D00111 H) +
  (6)*z^7*T (D00003 H)+(18)*z^6*T (D00013 H) +
  (18)*z^5*T (D00113 H)+(6)*z^4*T (D01113 H):=by
 rw[ex0023 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem nm7X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00022 (T H)) =
  (1)*z^9*T (D00000 H)+(3)*z^8*T (D00001 H) +
  (3)*z^7*T (D00011 H)+(1)*z^6*T (D00111 H) +
  (12)*z^6*T (D00003 H)+(36)*z^5*T (D00013 H) +
  (36)*z^4*T (D00113 H)+(12)*z^3*T (D01113 H):=by
 rw[ex0022 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00222 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(18)*z^8*T (D00003 H) +
  (36)*z^7*T (D00013 H)+(18)*z^6*T (D00113 H):=by
 rw[ex0222 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00001(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00001 (T H)) =
  (1)*z^6*T (D00000 H)+(4)*z^5*T (D00001 H) +
  (6)*z^4*T (D00011 H)+(4)*z^3*T (D00111 H) +
  (1)*z^2*T (D01111 H)+(-2)*z^4*T (D00002 H) +
  (-8)*z^3*T (D00012 H)+(-12)*z^2*T (D00112 H) +
  (-8)*z^1*T (D01112 H)+(-2)*T (D11112 H):=by
 rw[ex0001 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00013(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00013 (T H)) =
  (1)*z^9*T (D00000 H)+(3)*z^8*T (D00001 H) +
  (3)*z^7*T (D00011 H)+(1)*z^6*T (D00111 H) +
  (-2)*z^7*T (D00002 H)+(-6)*z^6*T (D00012 H) +
  (-6)*z^5*T (D00112 H)+(-2)*z^4*T (D01112 H):=by
 rw[ex0013 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem nb3c(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00012 (T H)) =
  (1)*z^8*T (D00000 H)+(3)*z^7*T (D00001 H) +
  (3)*z^6*T (D00011 H)+(1)*z^5*T (D00111 H) +
  (-2)*z^6*T (D00002 H)+(-6)*z^5*T (D00012 H) +
  (-6)*z^4*T (D00112 H)+(-2)*z^3*T (D01112 H) +
  (6)*z^5*T (D00003 H)+(18)*z^4*T (D00013 H) +
  (18)*z^3*T (D00113 H)+(6)*z^2*T (D01113 H) +
  (-12)*z^3*T (D00023 H)+(-36)*z^2*T (D00123 H):=by
 rw[ex0012 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00123(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00123 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(-2)*z^9*T (D00002 H) +
  (-4)*z^8*T (D00012 H)+(-2)*z^7*T (D00112 H) +
  (6)*z^8*T (D00003 H)+(12)*z^7*T (D00013 H) +
  (6)*z^6*T (D00113 H)+(-12)*z^6*T (D00023 H) +
  (-24)*z^5*T (D00123 H):=by
 rw[ex0123 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00122(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00122 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-2)*z^8*T (D00002 H) +
  (-4)*z^7*T (D00012 H)+(-2)*z^6*T (D00112 H) +
  (12)*z^7*T (D00003 H)+(24)*z^6*T (D00013 H) +
  (12)*z^5*T (D00113 H)+(-24)*z^5*T (D00023 H) +
  (-48)*z^4*T (D00123 H):=by
 rw[ex0122 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00011(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00011 (T H)) =
  (1)*z^7*T (D00000 H)+(3)*z^6*T (D00001 H) +
  (3)*z^5*T (D00011 H)+(1)*z^4*T (D00111 H) +
  (-4)*z^5*T (D00002 H)+(-12)*z^4*T (D00012 H) +
  (-12)*z^3*T (D00112 H)+(-4)*z^2*T (D01112 H) +
  (4)*z^3*T (D00022 H)+(12)*z^2*T (D00122 H) +
  (12)*z^1*T (D01122 H):=by
 rw[ex0011 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem ex00113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00113 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-4)*z^8*T (D00002 H) +
  (-8)*z^7*T (D00012 H)+(-4)*z^6*T (D00112 H) +
  (4)*z^6*T (D00022 H)+(8)*z^5*T (D00122 H) +
  (4)*z^4*T (D01122 H):=by
 rw[ex0113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem ex00112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00112 (T H)) =
  (1)*z^9*T (D00000 H)+(2)*z^8*T (D00001 H) +
  (1)*z^7*T (D00011 H)+(-4)*z^7*T (D00002 H) +
  (-8)*z^6*T (D00012 H)+(-4)*z^5*T (D00112 H) +
  (4)*z^5*T (D00022 H)+(8)*z^4*T (D00122 H) +
  (4)*z^3*T (D01122 H)+(6)*z^6*T (D00003 H) +
  (12)*z^5*T (D00013 H)+(6)*z^4*T (D00113 H) +
  (-24)*z^4*T (D00023 H)+(-48)*z^3*T (D00123 H):=by
 rw[ex0112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem ex00111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00111 (T H)) =
  (1)*z^8*T (D00000 H)+(2)*z^7*T (D00001 H) +
  (1)*z^6*T (D00011 H)+(-6)*z^6*T (D00002 H) +
  (-12)*z^5*T (D00012 H)+(-6)*z^4*T (D00112 H) +
  (12)*z^4*T (D00022 H)+(24)*z^3*T (D00122 H) +
  (12)*z^2*T (D01122 H)+(-8)*z^2*T (D00222 H):=by
 rw[ex0111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01113(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01113 (T H)) =
  (1)*z^11*T (D00000 H)+(1)*z^10*T (D00001 H) +
  (-6)*z^9*T (D00002 H)+(-6)*z^8*T (D00012 H) +
  (12)*z^7*T (D00022 H)+(12)*z^6*T (D00122 H) +
  (-8)*z^5*T (D00222 H):=by
 rw[ex1113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01112 (T H)) =
  (1)*z^10*T (D00000 H)+(1)*z^9*T (D00001 H) +
  (-6)*z^8*T (D00002 H)+(-6)*z^7*T (D00012 H) +
  (12)*z^6*T (D00022 H)+(12)*z^5*T (D00122 H) +
  (-8)*z^4*T (D00222 H)+(6)*z^7*T (D00003 H) +
  (6)*z^6*T (D00013 H)+(-36)*z^5*T (D00023 H) +
  (-36)*z^4*T (D00123 H):=by
 rw[ex1112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex01111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01111 (T H)) =
  (1)*z^9*T (D00000 H)+(1)*z^8*T (D00001 H) +
  (-8)*z^7*T (D00002 H)+(-8)*z^6*T (D00012 H) +
  (24)*z^5*T (D00022 H)+(24)*z^4*T (D00122 H) +
  (-32)*z^3*T (D00222 H):=by
 rw[ex1111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem ex11112(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11112 (T H)) =
  (1)*z^11*T (D00000 H)+(-8)*z^9*T (D00002 H) +
  (24)*z^7*T (D00022 H)+(-32)*z^5*T (D00222 H) +
  (6)*z^8*T (D00003 H)+(-48)*z^6*T (D00023 H):=by
 rw[ex1112 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi,die223 hi]
 all_goals ring1
private theorem ex11111(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11111 (T H)) =
  (1)*z^10*T (D00000 H)+(-10)*z^8*T (D00002 H) +
  (40)*z^6*T (D00022 H)+(-80)*z^4*T (D00222 H):=by
 rw[ex1111 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem nbh8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000 (T H)) =
  (1)*z^6*T (D000000 H)+(6)*z^5*T (D000001 H) +
  (15)*z^4*T (D000011 H)+(20)*z^3*T (D000111 H) +
  (15)*z^2*T (D001111 H)+(6)*z^1*T (D011111 H) +
  (1)*T (D111111 H):=by
 rw[nm7P α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem naA8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000003 (T H)) =
  (1)*z^9*T (D000000 H)+(5)*z^8*T (D000001 H) +
  (10)*z^7*T (D000011 H)+(10)*z^6*T (D000111 H) +
  (5)*z^5*T (D001111 H)+(1)*z^4*T (D011111 H):=by
 rw[ex00003 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem na2Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000033 (T H)) =
  (1)*z^12*T (D000000 H)+(4)*z^11*T (D000001 H) +
  (6)*z^10*T (D000011 H)+(4)*z^9*T (D000111 H) +
  (1)*z^8*T (D001111 H):=by
 rw[ex00033 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem na13(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000002 (T H)) =
  (1)*z^8*T (D000000 H)+(5)*z^7*T (D000001 H) +
  (10)*z^6*T (D000011 H)+(10)*z^5*T (D000111 H) +
  (5)*z^4*T (D001111 H)+(1)*z^3*T (D011111 H) +
  (6)*z^5*T (D000003 H)+(30)*z^4*T (D000013 H) +
  (60)*z^3*T (D000113 H)+(60)*z^2*T (D001113 H):=by
 rw[ex00002 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem naX4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000023 (T H)) =
  (1)*z^11*T (D000000 H)+(4)*z^10*T (D000001 H) +
  (6)*z^9*T (D000011 H)+(4)*z^8*T (D000111 H) +
  (1)*z^7*T (D001111 H)+(6)*z^8*T (D000003 H) +
  (24)*z^7*T (D000013 H)+(36)*z^6*T (D000113 H) +
  (24)*z^5*T (D001113 H):=by
 rw[ex00023 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem na2X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000022 (T H)) =
  (1)*z^10*T (D000000 H)+(4)*z^9*T (D000001 H) +
  (6)*z^8*T (D000011 H)+(4)*z^7*T (D000111 H) +
  (1)*z^6*T (D001111 H)+(12)*z^7*T (D000003 H) +
  (48)*z^6*T (D000013 H)+(72)*z^5*T (D000113 H) +
  (48)*z^4*T (D001113 H):=by
 rw[nm7X α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem ndn3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000222 (T H)) =
  (1)*z^12*T (D000000 H)+(3)*z^11*T (D000001 H) +
  (3)*z^10*T (D000011 H)+(1)*z^9*T (D000111 H) +
  (18)*z^9*T (D000003 H)+(54)*z^8*T (D000013 H) +
  (54)*z^7*T (D000113 H)+(18)*z^6*T (D001113 H):=by
 rw[ex00222 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem naL5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000001 (T H)) =
  (1)*z^7*T (D000000 H)+(5)*z^6*T (D000001 H) +
  (10)*z^5*T (D000011 H)+(10)*z^4*T (D000111 H) +
  (5)*z^3*T (D001111 H)+(1)*z^2*T (D011111 H) +
  (-2)*z^5*T (D000002 H)+(-10)*z^4*T (D000012 H) +
  (-20)*z^3*T (D000112 H)+(-20)*z^2*T (D001112 H) +
  (-10)*z^1*T (D011112 H):=by
 rw[ex00001 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem naN8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000013 (T H)) =
  (1)*z^10*T (D000000 H)+(4)*z^9*T (D000001 H) +
  (6)*z^8*T (D000011 H)+(4)*z^7*T (D000111 H) +
  (1)*z^6*T (D001111 H)+(-2)*z^8*T (D000002 H) +
  (-8)*z^7*T (D000012 H)+(-12)*z^6*T (D000112 H) +
  (-8)*z^5*T (D001112 H)+(-2)*z^4*T (D011112 H):=by
 rw[ex00013 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem nbi6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000012 (T H)) =
  (1)*z^9*T (D000000 H)+(4)*z^8*T (D000001 H) +
  (6)*z^7*T (D000011 H)+(4)*z^6*T (D000111 H) +
  (1)*z^5*T (D001111 H)+(-2)*z^7*T (D000002 H) +
  (-8)*z^6*T (D000012 H)+(-12)*z^5*T (D000112 H) +
  (-8)*z^4*T (D001112 H)+(-2)*z^3*T (D011112 H) +
  (6)*z^6*T (D000003 H)+(24)*z^5*T (D000013 H) +
  (36)*z^4*T (D000113 H)+(24)*z^3*T (D001113 H) +
  (-12)*z^4*T (D000023 H)+(-48)*z^3*T (D000123 H):=by
 rw[nb3c α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
 all_goals ring1
private theorem nm7W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000123 (T H)) =
  (1)*z^12*T (D000000 H)+(3)*z^11*T (D000001 H) +
  (3)*z^10*T (D000011 H)+(1)*z^9*T (D000111 H) +
  (-2)*z^10*T (D000002 H)+(-6)*z^9*T (D000012 H) +
  (-6)*z^8*T (D000112 H)+(-2)*z^7*T (D001112 H) +
  (6)*z^9*T (D000003 H)+(18)*z^8*T (D000013 H) +
  (18)*z^7*T (D000113 H)+(6)*z^6*T (D001113 H) +
  (-12)*z^7*T (D000023 H)+(-36)*z^6*T (D000123 H):=by
 rw[ex00123 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem nb3d(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000122 (T H)) =
  (1)*z^11*T (D000000 H)+(3)*z^10*T (D000001 H) +
  (3)*z^9*T (D000011 H)+(1)*z^8*T (D000111 H) +
  (-2)*z^9*T (D000002 H)+(-6)*z^8*T (D000012 H) +
  (-6)*z^7*T (D000112 H)+(-2)*z^6*T (D001112 H) +
  (12)*z^8*T (D000003 H)+(36)*z^7*T (D000013 H) +
  (36)*z^6*T (D000113 H)+(12)*z^5*T (D001113 H) +
  (-24)*z^6*T (D000023 H)+(-72)*z^5*T (D000123 H):=by
 rw[ex00122 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem na2V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000011 (T H)) =
  (1)*z^8*T (D000000 H)+(4)*z^7*T (D000001 H) +
  (6)*z^6*T (D000011 H)+(4)*z^5*T (D000111 H) +
  (1)*z^4*T (D001111 H)+(-4)*z^6*T (D000002 H) +
  (-16)*z^5*T (D000012 H)+(-24)*z^4*T (D000112 H) +
  (-16)*z^3*T (D001112 H)+(-4)*z^2*T (D011112 H) +
  (4)*z^4*T (D000022 H)+(16)*z^3*T (D000122 H) +
  (24)*z^2*T (D001122 H):=by
 rw[ex00011 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem naU6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000113 (T H)) =
  (1)*z^11*T (D000000 H)+(3)*z^10*T (D000001 H) +
  (3)*z^9*T (D000011 H)+(1)*z^8*T (D000111 H) +
  (-4)*z^9*T (D000002 H)+(-12)*z^8*T (D000012 H) +
  (-12)*z^7*T (D000112 H)+(-4)*z^6*T (D001112 H) +
  (4)*z^7*T (D000022 H)+(12)*z^6*T (D000122 H) +
  (12)*z^5*T (D001122 H):=by
 rw[ex00113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem nm7V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000112 (T H)) =
  (1)*z^10*T (D000000 H)+(3)*z^9*T (D000001 H) +
  (3)*z^8*T (D000011 H)+(1)*z^7*T (D000111 H) +
  (-4)*z^8*T (D000002 H)+(-12)*z^7*T (D000012 H) +
  (-12)*z^6*T (D000112 H)+(-4)*z^5*T (D001112 H) +
  (4)*z^6*T (D000022 H)+(12)*z^5*T (D000122 H) +
  (12)*z^4*T (D001122 H)+(6)*z^7*T (D000003 H) +
  (18)*z^6*T (D000013 H)+(18)*z^5*T (D000113 H) +
  (6)*z^4*T (D001113 H)+(-24)*z^5*T (D000023 H) +
  (-72)*z^4*T (D000123 H):=by
 rw[ex00112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1123 hi]
 all_goals ring1
private theorem na2Z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000111 (T H)) =
  (1)*z^9*T (D000000 H)+(3)*z^8*T (D000001 H) +
  (3)*z^7*T (D000011 H)+(1)*z^6*T (D000111 H) +
  (-6)*z^7*T (D000002 H)+(-18)*z^6*T (D000012 H) +
  (-18)*z^5*T (D000112 H)+(-6)*z^4*T (D001112 H) +
  (12)*z^5*T (D000022 H)+(36)*z^4*T (D000122 H) +
  (36)*z^3*T (D001122 H)+(-8)*z^3*T (D000222 H):=by
 rw[ex00111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem nb3f(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001113 (T H)) =
  (1)*z^12*T (D000000 H)+(2)*z^11*T (D000001 H) +
  (1)*z^10*T (D000011 H)+(-6)*z^10*T (D000002 H) +
  (-12)*z^9*T (D000012 H)+(-6)*z^8*T (D000112 H) +
  (12)*z^8*T (D000022 H)+(24)*z^7*T (D000122 H) +
  (12)*z^6*T (D001122 H)+(-8)*z^6*T (D000222 H):=by
 rw[ex01113 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem nb3e(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001112 (T H)) =
  (1)*z^11*T (D000000 H)+(2)*z^10*T (D000001 H) +
  (1)*z^9*T (D000011 H)+(-6)*z^9*T (D000002 H) +
  (-12)*z^8*T (D000012 H)+(-6)*z^7*T (D000112 H) +
  (12)*z^7*T (D000022 H)+(24)*z^6*T (D000122 H) +
  (12)*z^5*T (D001122 H)+(-8)*z^5*T (D000222 H) +
  (6)*z^8*T (D000003 H)+(12)*z^7*T (D000013 H) +
  (6)*z^6*T (D000113 H)+(-36)*z^6*T (D000023 H) +
  (-72)*z^5*T (D000123 H):=by
 rw[ex01112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi,die1222 hi]
 all_goals ring1
private theorem naN9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001111 (T H)) =
  (1)*z^10*T (D000000 H)+(2)*z^9*T (D000001 H) +
  (1)*z^8*T (D000011 H)+(-8)*z^8*T (D000002 H) +
  (-16)*z^7*T (D000012 H)+(-8)*z^6*T (D000112 H) +
  (24)*z^6*T (D000022 H)+(48)*z^5*T (D000122 H) +
  (24)*z^4*T (D001122 H)+(-32)*z^4*T (D000222 H):=by
 rw[ex01111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem nm7Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D011112 (T H)) =
  (1)*z^12*T (D000000 H)+(1)*z^11*T (D000001 H) +
  (-8)*z^10*T (D000002 H)+(-8)*z^9*T (D000012 H) +
  (24)*z^8*T (D000022 H)+(24)*z^7*T (D000122 H) +
  (-32)*z^6*T (D000222 H)+(6)*z^9*T (D000003 H) +
  (6)*z^8*T (D000013 H)+(-48)*z^7*T (D000023 H) +
  (-48)*z^6*T (D000123 H):=by
 rw[ex11112 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem naO0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D011111 (T H)) =
  (1)*z^11*T (D000000 H)+(1)*z^10*T (D000001 H) +
  (-10)*z^9*T (D000002 H)+(-10)*z^8*T (D000012 H) +
  (40)*z^7*T (D000022 H)+(40)*z^6*T (D000122 H) +
  (-80)*z^5*T (D000222 H):=by
 rw[ex11111 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem nbi8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D111111 (T H)) =
  (1)*z^12*T (D000000 H)+(-12)*z^10*T (D000002 H) +
  (60)*z^8*T (D000022 H)+(-160)*z^6*T (D000222 H):=by
 rw[ex11111 α β hi ht]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem naA5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000 (T H)) =
  (1)*z^7*T (D0000000 H)+(7)*z^6*T (D0000001 H) +
  (21)*z^5*T (D0000011 H)+(35)*z^4*T (D0000111 H) +
  (35)*z^3*T (D0001111 H)+(21)*z^2*T (D0011111 H) +
  (7)*z^1*T (D0111111 H):=by
 rw[nbh8 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem naA7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000003 (T H)) =
  (1)*z^10*T (D0000000 H)+(6)*z^9*T (D0000001 H) +
  (15)*z^8*T (D0000011 H)+(20)*z^7*T (D0000111 H) +
  (15)*z^6*T (D0001111 H)+(6)*z^5*T (D0011111 H) +
  (1)*z^4*T (D0111111 H):=by
 rw[naA8 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem na2U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000002 (T H)) =
  (1)*z^9*T (D0000000 H)+(6)*z^8*T (D0000001 H) +
  (15)*z^7*T (D0000011 H)+(20)*z^6*T (D0000111 H) +
  (15)*z^5*T (D0001111 H)+(6)*z^4*T (D0011111 H) +
  (1)*z^3*T (D0111111 H)+(6)*z^6*T (D0000003 H) +
  (36)*z^5*T (D0000013 H)+(90)*z^4*T (D0000113 H) +
  (120)*z^3*T (D0001113 H):=by
 rw[na13 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem na0M(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000023 (T H)) =
  (1)*z^12*T (D0000000 H)+(5)*z^11*T (D0000001 H) +
  (10)*z^10*T (D0000011 H)+(10)*z^9*T (D0000111 H) +
  (5)*z^8*T (D0001111 H)+(1)*z^7*T (D0011111 H) +
  (6)*z^9*T (D0000003 H)+(30)*z^8*T (D0000013 H) +
  (60)*z^7*T (D0000113 H)+(60)*z^6*T (D0001113 H):=by
 rw[naX4 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem na0L(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000022 (T H)) =
  (1)*z^11*T (D0000000 H)+(5)*z^10*T (D0000001 H) +
  (10)*z^9*T (D0000011 H)+(10)*z^8*T (D0000111 H) +
  (5)*z^7*T (D0001111 H)+(1)*z^6*T (D0011111 H) +
  (12)*z^8*T (D0000003 H)+(60)*z^7*T (D0000013 H) +
  (120)*z^6*T (D0000113 H)+(120)*z^5*T (D0001113 H):=by
 rw[na2X α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem naL4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000001 (T H)) =
  (1)*z^8*T (D0000000 H)+(6)*z^7*T (D0000001 H) +
  (15)*z^6*T (D0000011 H)+(20)*z^5*T (D0000111 H) +
  (15)*z^4*T (D0001111 H)+(6)*z^3*T (D0011111 H) +
  (1)*z^2*T (D0111111 H)+(-2)*z^6*T (D0000002 H) +
  (-12)*z^5*T (D0000012 H)+(-30)*z^4*T (D0000112 H) +
  (-40)*z^3*T (D0001112 H)+(-30)*z^2*T (D0011112 H):=by
 rw[naL5 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem naQ2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000013 (T H)) =
  (1)*z^11*T (D0000000 H)+(5)*z^10*T (D0000001 H) +
  (10)*z^9*T (D0000011 H)+(10)*z^8*T (D0000111 H) +
  (5)*z^7*T (D0001111 H)+(1)*z^6*T (D0011111 H) +
  (-2)*z^9*T (D0000002 H)+(-10)*z^8*T (D0000012 H) +
  (-20)*z^7*T (D0000112 H)+(-20)*z^6*T (D0001112 H) +
  (-10)*z^5*T (D0011112 H):=by
 rw[naN8 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem nbi3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000012 (T H)) =
  (1)*z^10*T (D0000000 H)+(5)*z^9*T (D0000001 H) +
  (10)*z^8*T (D0000011 H)+(10)*z^7*T (D0000111 H) +
  (5)*z^6*T (D0001111 H)+(1)*z^5*T (D0011111 H) +
  (-2)*z^8*T (D0000002 H)+(-10)*z^7*T (D0000012 H) +
  (-20)*z^6*T (D0000112 H)+(-20)*z^5*T (D0001112 H) +
  (-10)*z^4*T (D0011112 H)+(6)*z^7*T (D0000003 H) +
  (30)*z^6*T (D0000013 H)+(60)*z^5*T (D0000113 H) +
  (60)*z^4*T (D0001113 H)+(-12)*z^5*T (D0000023 H) +
  (-60)*z^4*T (D0000123 H):=by
 rw[nbi6 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem nbi7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000122 (T H)) =
  (1)*z^12*T (D0000000 H)+(4)*z^11*T (D0000001 H) +
  (6)*z^10*T (D0000011 H)+(4)*z^9*T (D0000111 H) +
  (1)*z^8*T (D0001111 H)+(-2)*z^10*T (D0000002 H) +
  (-8)*z^9*T (D0000012 H)+(-12)*z^8*T (D0000112 H) +
  (-8)*z^7*T (D0001112 H)+(-2)*z^6*T (D0011112 H) +
  (12)*z^9*T (D0000003 H)+(48)*z^8*T (D0000013 H) +
  (72)*z^7*T (D0000113 H)+(48)*z^6*T (D0001113 H) +
  (-24)*z^7*T (D0000023 H)+(-96)*z^6*T (D0000123 H):=by
 rw[nb3d α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
 all_goals ring1
private theorem naU5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000011 (T H)) =
  (1)*z^9*T (D0000000 H)+(5)*z^8*T (D0000001 H) +
  (10)*z^7*T (D0000011 H)+(10)*z^6*T (D0000111 H) +
  (5)*z^5*T (D0001111 H)+(1)*z^4*T (D0011111 H) +
  (-4)*z^7*T (D0000002 H)+(-20)*z^6*T (D0000012 H) +
  (-40)*z^5*T (D0000112 H)+(-40)*z^4*T (D0001112 H) +
  (-20)*z^3*T (D0011112 H)+(4)*z^5*T (D0000022 H) +
  (20)*z^4*T (D0000122 H)+(40)*z^3*T (D0001122 H):=by
 rw[na2V α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem na2W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000113 (T H)) =
  (1)*z^12*T (D0000000 H)+(4)*z^11*T (D0000001 H) +
  (6)*z^10*T (D0000011 H)+(4)*z^9*T (D0000111 H) +
  (1)*z^8*T (D0001111 H)+(-4)*z^10*T (D0000002 H) +
  (-16)*z^9*T (D0000012 H)+(-24)*z^8*T (D0000112 H) +
  (-16)*z^7*T (D0001112 H)+(-4)*z^6*T (D0011112 H) +
  (4)*z^8*T (D0000022 H)+(16)*z^7*T (D0000122 H) +
  (24)*z^6*T (D0001122 H):=by
 rw[naU6 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem nbi5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000112 (T H)) =
  (1)*z^11*T (D0000000 H)+(4)*z^10*T (D0000001 H) +
  (6)*z^9*T (D0000011 H)+(4)*z^8*T (D0000111 H) +
  (1)*z^7*T (D0001111 H)+(-4)*z^9*T (D0000002 H) +
  (-16)*z^8*T (D0000012 H)+(-24)*z^7*T (D0000112 H) +
  (-16)*z^6*T (D0001112 H)+(-4)*z^5*T (D0011112 H) +
  (4)*z^7*T (D0000022 H)+(16)*z^6*T (D0000122 H) +
  (24)*z^5*T (D0001122 H)+(6)*z^8*T (D0000003 H) +
  (24)*z^7*T (D0000013 H)+(36)*z^6*T (D0000113 H) +
  (24)*z^5*T (D0001113 H)+(-24)*z^6*T (D0000023 H) +
  (-96)*z^5*T (D0000123 H):=by
 rw[nm7V α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die11122 hi,die1123 hi]
 all_goals ring1
private theorem na0c(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000111 (T H)) =
  (1)*z^10*T (D0000000 H)+(4)*z^9*T (D0000001 H) +
  (6)*z^8*T (D0000011 H)+(4)*z^7*T (D0000111 H) +
  (1)*z^6*T (D0001111 H)+(-6)*z^8*T (D0000002 H) +
  (-24)*z^7*T (D0000012 H)+(-36)*z^6*T (D0000112 H) +
  (-24)*z^5*T (D0001112 H)+(-6)*z^4*T (D0011112 H) +
  (12)*z^6*T (D0000022 H)+(48)*z^5*T (D0000122 H) +
  (72)*z^4*T (D0001122 H)+(-8)*z^4*T (D0000222 H):=by
 rw[na2Z α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem na0d(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0001111 (T H)) =
  (1)*z^11*T (D0000000 H)+(3)*z^10*T (D0000001 H) +
  (3)*z^9*T (D0000011 H)+(1)*z^8*T (D0000111 H) +
  (-8)*z^9*T (D0000002 H)+(-24)*z^8*T (D0000012 H) +
  (-24)*z^7*T (D0000112 H)+(-8)*z^6*T (D0001112 H) +
  (24)*z^7*T (D0000022 H)+(72)*z^6*T (D0000122 H) +
  (72)*z^5*T (D0001122 H)+(-32)*z^5*T (D0000222 H):=by
 rw[naN9 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem na14(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0011111 (T H)) =
  (1)*z^12*T (D0000000 H)+(2)*z^11*T (D0000001 H) +
  (1)*z^10*T (D0000011 H)+(-10)*z^10*T (D0000002 H) +
  (-20)*z^9*T (D0000012 H)+(-10)*z^8*T (D0000112 H) +
  (40)*z^8*T (D0000022 H)+(80)*z^7*T (D0000122 H) +
  (40)*z^6*T (D0001122 H)+(-80)*z^6*T (D0000222 H):=by
 rw[naO0 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem naN5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000 (T H)) =
  (1)*z^8*T (D00000000 H)+(8)*z^7*T (D00000001 H) +
  (28)*z^6*T (D00000011 H)+(56)*z^5*T (D00000111 H) +
  (70)*z^4*T (D00001111 H)+(56)*z^3*T (D00011111 H) +
  (28)*z^2*T (D00111111 H):=by
 rw[naA5 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem naH7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000003 (T H)) =
  (1)*z^11*T (D00000000 H)+(7)*z^10*T (D00000001 H) +
  (21)*z^9*T (D00000011 H)+(35)*z^8*T (D00000111 H) +
  (35)*z^7*T (D00001111 H)+(21)*z^6*T (D00011111 H) +
  (7)*z^5*T (D00111111 H):=by
 rw[naA7 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem na12(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000002 (T H)) =
  (1)*z^10*T (D00000000 H)+(7)*z^9*T (D00000001 H) +
  (21)*z^8*T (D00000011 H)+(35)*z^7*T (D00000111 H) +
  (35)*z^6*T (D00001111 H)+(21)*z^5*T (D00011111 H) +
  (7)*z^4*T (D00111111 H)+(6)*z^7*T (D00000003 H) +
  (42)*z^6*T (D00000013 H)+(126)*z^5*T (D00000113 H) +
  (210)*z^4*T (D00001113 H):=by
 rw[na2U α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem ndn0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000023 (T H)) =
  (1)*z^13*T (D00000000 H)+(6)*z^12*T (D00000001 H) +
  (15)*z^11*T (D00000011 H)+(20)*z^10*T (D00000111 H) +
  (15)*z^9*T (D00001111 H)+(6)*z^8*T (D00011111 H) +
  (1)*z^7*T (D00111111 H)+(6)*z^10*T (D00000003 H) +
  (36)*z^9*T (D00000013 H)+(90)*z^8*T (D00000113 H) +
  (120)*z^7*T (D00001113 H):=by
 rw[na0M α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem nb3a(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000022 (T H)) =
  (1)*z^12*T (D00000000 H)+(6)*z^11*T (D00000001 H) +
  (15)*z^10*T (D00000011 H)+(20)*z^9*T (D00000111 H) +
  (15)*z^8*T (D00001111 H)+(6)*z^7*T (D00011111 H) +
  (1)*z^6*T (D00111111 H)+(12)*z^9*T (D00000003 H) +
  (72)*z^8*T (D00000013 H)+(180)*z^7*T (D00000113 H) +
  (240)*z^6*T (D00001113 H):=by
 rw[na0L α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem na0a(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000001 (T H)) =
  (1)*z^9*T (D00000000 H)+(7)*z^8*T (D00000001 H) +
  (21)*z^7*T (D00000011 H)+(35)*z^6*T (D00000111 H) +
  (35)*z^5*T (D00001111 H)+(21)*z^4*T (D00011111 H) +
  (7)*z^3*T (D00111111 H)+(-2)*z^7*T (D00000002 H) +
  (-14)*z^6*T (D00000012 H)+(-42)*z^5*T (D00000112 H) +
  (-70)*z^4*T (D00001112 H)+(-70)*z^3*T (D00011112 H):=by
 rw[naL4 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem naN7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000013 (T H)) =
  (1)*z^12*T (D00000000 H)+(6)*z^11*T (D00000001 H) +
  (15)*z^10*T (D00000011 H)+(20)*z^9*T (D00000111 H) +
  (15)*z^8*T (D00001111 H)+(6)*z^7*T (D00011111 H) +
  (1)*z^6*T (D00111111 H)+(-2)*z^10*T (D00000002 H) +
  (-12)*z^9*T (D00000012 H)+(-30)*z^8*T (D00000112 H) +
  (-40)*z^7*T (D00001112 H)+(-30)*z^6*T (D00011112 H):=by
 rw[naQ2 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem nbi2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000012 (T H)) =
  (1)*z^11*T (D00000000 H)+(6)*z^10*T (D00000001 H) +
  (15)*z^9*T (D00000011 H)+(20)*z^8*T (D00000111 H) +
  (15)*z^7*T (D00001111 H)+(6)*z^6*T (D00011111 H) +
  (1)*z^5*T (D00111111 H)+(-2)*z^9*T (D00000002 H) +
  (-12)*z^8*T (D00000012 H)+(-30)*z^7*T (D00000112 H) +
  (-40)*z^6*T (D00001112 H)+(-30)*z^5*T (D00011112 H) +
  (6)*z^8*T (D00000003 H)+(36)*z^7*T (D00000013 H) +
  (90)*z^6*T (D00000113 H)+(120)*z^5*T (D00001113 H) +
  (-12)*z^6*T (D00000023 H)+(-72)*z^5*T (D00000123 H):=by
 rw[nbi3 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem nm7T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000122 (T H)) =
  (1)*z^13*T (D00000000 H)+(5)*z^12*T (D00000001 H) +
  (10)*z^11*T (D00000011 H)+(10)*z^10*T (D00000111 H) +
  (5)*z^9*T (D00001111 H)+(1)*z^8*T (D00011111 H) +
  (-2)*z^11*T (D00000002 H)+(-10)*z^10*T (D00000012 H) +
  (-20)*z^9*T (D00000112 H)+(-20)*z^8*T (D00001112 H) +
  (-10)*z^7*T (D00011112 H)+(12)*z^10*T (D00000003 H) +
  (60)*z^9*T (D00000013 H)+(120)*z^8*T (D00000113 H) +
  (120)*z^7*T (D00001113 H)+(-24)*z^8*T (D00000023 H) +
  (-120)*z^7*T (D00000123 H):=by
 rw[nbi7 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem na0K(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000011 (T H)) =
  (1)*z^10*T (D00000000 H)+(6)*z^9*T (D00000001 H) +
  (15)*z^8*T (D00000011 H)+(20)*z^7*T (D00000111 H) +
  (15)*z^6*T (D00001111 H)+(6)*z^5*T (D00011111 H) +
  (1)*z^4*T (D00111111 H)+(-4)*z^8*T (D00000002 H) +
  (-24)*z^7*T (D00000012 H)+(-60)*z^6*T (D00000112 H) +
  (-80)*z^5*T (D00001112 H)+(-60)*z^4*T (D00011112 H) +
  (4)*z^6*T (D00000022 H)+(24)*z^5*T (D00000122 H) +
  (60)*z^4*T (D00001122 H):=by
 rw[naU5 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem ndn2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000113 (T H)) =
  (1)*z^13*T (D00000000 H)+(5)*z^12*T (D00000001 H) +
  (10)*z^11*T (D00000011 H)+(10)*z^10*T (D00000111 H) +
  (5)*z^9*T (D00001111 H)+(1)*z^8*T (D00011111 H) +
  (-4)*z^11*T (D00000002 H)+(-20)*z^10*T (D00000012 H) +
  (-40)*z^9*T (D00000112 H)+(-40)*z^8*T (D00001112 H) +
  (-20)*z^7*T (D00011112 H)+(4)*z^9*T (D00000022 H) +
  (20)*z^8*T (D00000122 H)+(40)*z^7*T (D00001122 H):=by
 rw[na2W α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem ndn1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000112 (T H)) =
  (1)*z^12*T (D00000000 H)+(5)*z^11*T (D00000001 H) +
  (10)*z^10*T (D00000011 H)+(10)*z^9*T (D00000111 H) +
  (5)*z^8*T (D00001111 H)+(1)*z^7*T (D00011111 H) +
  (-4)*z^10*T (D00000002 H)+(-20)*z^9*T (D00000012 H) +
  (-40)*z^8*T (D00000112 H)+(-40)*z^7*T (D00001112 H) +
  (-20)*z^6*T (D00011112 H)+(4)*z^8*T (D00000022 H) +
  (20)*z^7*T (D00000122 H)+(40)*z^6*T (D00001122 H) +
  (6)*z^9*T (D00000003 H)+(30)*z^8*T (D00000013 H) +
  (60)*z^7*T (D00000113 H)+(60)*z^6*T (D00001113 H) +
  (-24)*z^7*T (D00000023 H)+(-120)*z^6*T (D00000123 H):=by
 rw[nbi5 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
 all_goals ring1
private theorem na5L(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000111 (T H)) =
  (1)*z^11*T (D00000000 H)+(5)*z^10*T (D00000001 H) +
  (10)*z^9*T (D00000011 H)+(10)*z^8*T (D00000111 H) +
  (5)*z^7*T (D00001111 H)+(1)*z^6*T (D00011111 H) +
  (-6)*z^9*T (D00000002 H)+(-30)*z^8*T (D00000012 H) +
  (-60)*z^7*T (D00000112 H)+(-60)*z^6*T (D00001112 H) +
  (-30)*z^5*T (D00011112 H)+(12)*z^7*T (D00000022 H) +
  (60)*z^6*T (D00000122 H)+(120)*z^5*T (D00001122 H) +
  (-8)*z^5*T (D00000222 H):=by
 rw[na0c α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem nbi4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00001111 (T H)) =
  (1)*z^12*T (D00000000 H)+(4)*z^11*T (D00000001 H) +
  (6)*z^10*T (D00000011 H)+(4)*z^9*T (D00000111 H) +
  (1)*z^8*T (D00001111 H)+(-8)*z^10*T (D00000002 H) +
  (-32)*z^9*T (D00000012 H)+(-48)*z^8*T (D00000112 H) +
  (-32)*z^7*T (D00001112 H)+(-8)*z^6*T (D00011112 H) +
  (24)*z^8*T (D00000022 H)+(96)*z^7*T (D00000122 H) +
  (144)*z^6*T (D00001122 H)+(-32)*z^6*T (D00000222 H):=by
 rw[na0d α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem nm7U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00011111 (T H)) =
  (1)*z^13*T (D00000000 H)+(3)*z^12*T (D00000001 H) +
  (3)*z^11*T (D00000011 H)+(1)*z^10*T (D00000111 H) +
  (-10)*z^11*T (D00000002 H)+(-30)*z^10*T (D00000012 H) +
  (-30)*z^9*T (D00000112 H)+(-10)*z^8*T (D00001112 H) +
  (40)*z^9*T (D00000022 H)+(120)*z^8*T (D00000122 H) +
  (120)*z^7*T (D00001122 H)+(-80)*z^7*T (D00000222 H):=by
 rw[na14 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem na2R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000000 (T H)) =
  (1)*z^9*T (D000000000 H)+(9)*z^8*T (D000000001 H) +
  (36)*z^7*T (D000000011 H)+(84)*z^6*T (D000000111 H) +
  (126)*z^5*T (D000001111 H)+(126)*z^4*T (D000011111 H) +
  (84)*z^3*T (D000111111 H):=by
 rw[naN5 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem naA6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000003 (T H)) =
  (1)*z^12*T (D000000000 H)+(8)*z^11*T (D000000001 H) +
  (28)*z^10*T (D000000011 H)+(56)*z^9*T (D000000111 H) +
  (70)*z^8*T (D000001111 H)+(56)*z^7*T (D000011111 H) +
  (28)*z^6*T (D000111111 H):=by
 rw[naH7 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem na11(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000002 (T H)) =
  (1)*z^11*T (D000000000 H)+(8)*z^10*T (D000000001 H) +
  (28)*z^9*T (D000000011 H)+(56)*z^8*T (D000000111 H) +
  (70)*z^7*T (D000001111 H)+(56)*z^6*T (D000011111 H) +
  (28)*z^5*T (D000111111 H)+(6)*z^8*T (D000000003 H) +
  (48)*z^7*T (D000000013 H)+(168)*z^6*T (D000000113 H) +
  (336)*z^5*T (D000001113 H):=by
 rw[na12 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem ndm9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000022 (T H)) =
  (1)*z^13*T (D000000000 H)+(7)*z^12*T (D000000001 H) +
  (21)*z^11*T (D000000011 H)+(35)*z^10*T (D000000111 H) +
  (35)*z^9*T (D000001111 H)+(21)*z^8*T (D000011111 H) +
  (7)*z^7*T (D000111111 H)+(12)*z^10*T (D000000003 H) +
  (84)*z^9*T (D000000013 H)+(252)*z^8*T (D000000113 H) +
  (420)*z^7*T (D000001113 H):=by
 rw[nb3a α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem naZ9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000001 (T H)) =
  (1)*z^10*T (D000000000 H)+(8)*z^9*T (D000000001 H) +
  (28)*z^8*T (D000000011 H)+(56)*z^7*T (D000000111 H) +
  (70)*z^6*T (D000001111 H)+(56)*z^5*T (D000011111 H) +
  (28)*z^4*T (D000111111 H)+(-2)*z^8*T (D000000002 H) +
  (-16)*z^7*T (D000000012 H)+(-56)*z^6*T (D000000112 H) +
  (-112)*z^5*T (D000001112 H)+(-140)*z^4*T (D000011112 H):=by
 rw[na0a α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem na0b(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000013 (T H)) =
  (1)*z^13*T (D000000000 H)+(7)*z^12*T (D000000001 H) +
  (21)*z^11*T (D000000011 H)+(35)*z^10*T (D000000111 H) +
  (35)*z^9*T (D000001111 H)+(21)*z^8*T (D000011111 H) +
  (7)*z^7*T (D000111111 H)+(-2)*z^11*T (D000000002 H) +
  (-14)*z^10*T (D000000012 H)+(-42)*z^9*T (D000000112 H) +
  (-70)*z^8*T (D000001112 H)+(-70)*z^7*T (D000011112 H):=by
 rw[naN7 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem nbi1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000012 (T H)) =
  (1)*z^12*T (D000000000 H)+(7)*z^11*T (D000000001 H) +
  (21)*z^10*T (D000000011 H)+(35)*z^9*T (D000000111 H) +
  (35)*z^8*T (D000001111 H)+(21)*z^7*T (D000011111 H) +
  (7)*z^6*T (D000111111 H)+(-2)*z^10*T (D000000002 H) +
  (-14)*z^9*T (D000000012 H)+(-42)*z^8*T (D000000112 H) +
  (-70)*z^7*T (D000001112 H)+(-70)*z^6*T (D000011112 H) +
  (6)*z^9*T (D000000003 H)+(42)*z^8*T (D000000013 H) +
  (126)*z^7*T (D000000113 H)+(210)*z^6*T (D000001113 H) +
  (-12)*z^7*T (D000000023 H)+(-84)*z^6*T (D000000123 H):=by
 rw[nbi2 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem na0J(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000011 (T H)) =
  (1)*z^11*T (D000000000 H)+(7)*z^10*T (D000000001 H) +
  (21)*z^9*T (D000000011 H)+(35)*z^8*T (D000000111 H) +
  (35)*z^7*T (D000001111 H)+(21)*z^6*T (D000011111 H) +
  (7)*z^5*T (D000111111 H)+(-4)*z^9*T (D000000002 H) +
  (-28)*z^8*T (D000000012 H)+(-84)*z^7*T (D000000112 H) +
  (-140)*z^6*T (D000001112 H)+(-140)*z^5*T (D000011112 H) +
  (4)*z^7*T (D000000022 H)+(28)*z^6*T (D000000122 H) +
  (84)*z^5*T (D000001122 H):=by
 rw[na0K α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
 all_goals ring1
private theorem nm7S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000112 (T H)) =
  (1)*z^13*T (D000000000 H)+(6)*z^12*T (D000000001 H) +
  (15)*z^11*T (D000000011 H)+(20)*z^10*T (D000000111 H) +
  (15)*z^9*T (D000001111 H)+(6)*z^8*T (D000011111 H) +
  (1)*z^7*T (D000111111 H)+(-4)*z^11*T (D000000002 H) +
  (-24)*z^10*T (D000000012 H)+(-60)*z^9*T (D000000112 H) +
  (-80)*z^8*T (D000001112 H)+(-60)*z^7*T (D000011112 H) +
  (4)*z^9*T (D000000022 H)+(24)*z^8*T (D000000122 H) +
  (60)*z^7*T (D000001122 H)+(6)*z^10*T (D000000003 H) +
  (36)*z^9*T (D000000013 H)+(90)*z^8*T (D000000113 H) +
  (120)*z^7*T (D000001113 H)+(-24)*z^8*T (D000000023 H) +
  (-144)*z^7*T (D000000123 H):=by
 rw[ndn1 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
 all_goals ring1
private theorem na2T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000000111 (T H)) =
  (1)*z^12*T (D000000000 H)+(6)*z^11*T (D000000001 H) +
  (15)*z^10*T (D000000011 H)+(20)*z^9*T (D000000111 H) +
  (15)*z^8*T (D000001111 H)+(6)*z^7*T (D000011111 H) +
  (1)*z^6*T (D000111111 H)+(-6)*z^10*T (D000000002 H) +
  (-36)*z^9*T (D000000012 H)+(-90)*z^8*T (D000000112 H) +
  (-120)*z^7*T (D000001112 H)+(-90)*z^6*T (D000011112 H) +
  (12)*z^8*T (D000000022 H)+(72)*z^7*T (D000000122 H) +
  (180)*z^6*T (D000001122 H)+(-8)*z^6*T (D000000222 H):=by
 rw[na5L α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem nb3b(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D000001111 (T H)) =
  (1)*z^13*T (D000000000 H)+(5)*z^12*T (D000000001 H) +
  (10)*z^11*T (D000000011 H)+(10)*z^10*T (D000000111 H) +
  (5)*z^9*T (D000001111 H)+(1)*z^8*T (D000011111 H) +
  (-8)*z^11*T (D000000002 H)+(-40)*z^10*T (D000000012 H) +
  (-80)*z^9*T (D000000112 H)+(-80)*z^8*T (D000001112 H) +
  (-40)*z^7*T (D000011112 H)+(24)*z^9*T (D000000022 H) +
  (120)*z^8*T (D000000122 H)+(240)*z^7*T (D000001122 H) +
  (-32)*z^7*T (D000000222 H):=by
 rw[nbi4 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem naN6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000003 (T H)) =
  (1)*z^13*T (D0000000000 H)+(9)*z^12*T (D0000000001 H) +
  (36)*z^11*T (D0000000011 H)+(84)*z^10*T (D0000000111 H) +
  (126)*z^9*T (D0000001111 H)+(126)*z^8*T (D0000011111 H) +
  (84)*z^7*T (D0000111111 H):=by
 rw[naA6 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem na5J(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000002 (T H)) =
  (1)*z^12*T (D0000000000 H)+(9)*z^11*T (D0000000001 H) +
  (36)*z^10*T (D0000000011 H)+(84)*z^9*T (D0000000111 H) +
  (126)*z^8*T (D0000001111 H)+(126)*z^7*T (D0000011111 H) +
  (84)*z^6*T (D0000111111 H)+(6)*z^9*T (D0000000003 H) +
  (54)*z^8*T (D0000000013 H)+(216)*z^7*T (D0000000113 H) +
  (504)*z^6*T (D0000001113 H):=by
 rw[na11 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem na5I(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000001 (T H)) =
  (1)*z^11*T (D0000000000 H)+(9)*z^10*T (D0000000001 H) +
  (36)*z^9*T (D0000000011 H)+(84)*z^8*T (D0000000111 H) +
  (126)*z^7*T (D0000001111 H)+(126)*z^6*T (D0000011111 H) +
  (84)*z^5*T (D0000111111 H)+(-2)*z^9*T (D0000000002 H) +
  (-18)*z^8*T (D0000000012 H)+(-72)*z^7*T (D0000000112 H) +
  (-168)*z^6*T (D0000001112 H)+(-252)*z^5*T (D0000011112 H):=by
 rw[naZ9 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem nbi0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000013 (T H)) =
  (1)*z^14*T (D0000000000 H)+(8)*z^13*T (D0000000001 H) +
  (28)*z^12*T (D0000000011 H)+(56)*z^11*T (D0000000111 H) +
  (70)*z^10*T (D0000001111 H)+(56)*z^9*T (D0000011111 H) +
  (28)*z^8*T (D0000111111 H)+(-2)*z^12*T (D0000000002 H) +
  (-16)*z^11*T (D0000000012 H)+(-56)*z^10*T (D0000000112 H) +
  (-112)*z^9*T (D0000001112 H)+(-140)*z^8*T (D0000011112 H):=by
 rw[na0b α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem nb28(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000012 (T H)) =
  (1)*z^13*T (D0000000000 H)+(8)*z^12*T (D0000000001 H) +
  (28)*z^11*T (D0000000011 H)+(56)*z^10*T (D0000000111 H) +
  (70)*z^9*T (D0000001111 H)+(56)*z^8*T (D0000011111 H) +
  (28)*z^7*T (D0000111111 H)+(-2)*z^11*T (D0000000002 H) +
  (-16)*z^10*T (D0000000012 H)+(-56)*z^9*T (D0000000112 H) +
  (-112)*z^8*T (D0000001112 H)+(-140)*z^7*T (D0000011112 H) +
  (6)*z^10*T (D0000000003 H)+(48)*z^9*T (D0000000013 H) +
  (168)*z^8*T (D0000000113 H)+(336)*z^7*T (D0000001113 H) +
  (-12)*z^8*T (D0000000023 H)+(-96)*z^7*T (D0000000123 H):=by
 rw[nbi1 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem na5K(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000011 (T H)) =
  (1)*z^12*T (D0000000000 H)+(8)*z^11*T (D0000000001 H) +
  (28)*z^10*T (D0000000011 H)+(56)*z^9*T (D0000000111 H) +
  (70)*z^8*T (D0000001111 H)+(56)*z^7*T (D0000011111 H) +
  (28)*z^6*T (D0000111111 H)+(-4)*z^10*T (D0000000002 H) +
  (-32)*z^9*T (D0000000012 H)+(-112)*z^8*T (D0000000112 H) +
  (-224)*z^7*T (D0000001112 H)+(-280)*z^6*T (D0000011112 H) +
  (4)*z^8*T (D0000000022 H)+(32)*z^7*T (D0000000122 H) +
  (112)*z^6*T (D0000001122 H):=by
 rw[na0J α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
 all_goals ring1
private theorem nb29(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0000000111 (T H)) =
  (1)*z^13*T (D0000000000 H)+(7)*z^12*T (D0000000001 H) +
  (21)*z^11*T (D0000000011 H)+(35)*z^10*T (D0000000111 H) +
  (35)*z^9*T (D0000001111 H)+(21)*z^8*T (D0000011111 H) +
  (7)*z^7*T (D0000111111 H)+(-6)*z^11*T (D0000000002 H) +
  (-42)*z^10*T (D0000000012 H)+(-126)*z^9*T (D0000000112 H) +
  (-210)*z^8*T (D0000001112 H)+(-210)*z^7*T (D0000011112 H) +
  (12)*z^9*T (D0000000022 H)+(84)*z^8*T (D0000000122 H) +
  (252)*z^7*T (D0000001122 H)+(-8)*z^7*T (D0000000222 H):=by
 rw[na2T α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem na2S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000003 (T H)) =
  (1)*z^14*T (D00000000000 H)+(10)*z^13*T (D00000000001 H) +
  (45)*z^12*T (D00000000011 H)+(120)*z^11*T (D00000000111 H) +
  (210)*z^10*T (D00000001111 H)+(252)*z^9*T (D00000011111 H) +
  (210)*z^8*T (D00000111111 H):=by
 rw[naN6 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem ndm7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000002 (T H)) =
  (1)*z^13*T (D00000000000 H)+(10)*z^12*T (D00000000001 H) +
  (45)*z^11*T (D00000000011 H)+(120)*z^10*T (D00000000111 H) +
  (210)*z^9*T (D00000001111 H)+(252)*z^8*T (D00000011111 H) +
  (210)*z^7*T (D00000111111 H)+(6)*z^10*T (D00000000003 H) +
  (60)*z^9*T (D00000000013 H)+(270)*z^8*T (D00000000113 H) +
  (720)*z^7*T (D00000001113 H):=by
 rw[na5J α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem nbh9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000001 (T H)) =
  (1)*z^12*T (D00000000000 H)+(10)*z^11*T (D00000000001 H) +
  (45)*z^10*T (D00000000011 H)+(120)*z^9*T (D00000000111 H) +
  (210)*z^8*T (D00000001111 H)+(252)*z^7*T (D00000011111 H) +
  (210)*z^6*T (D00000111111 H)+(-2)*z^10*T (D00000000002 H) +
  (-20)*z^9*T (D00000000012 H)+(-90)*z^8*T (D00000000112 H) +
  (-240)*z^7*T (D00000001112 H)+(-420)*z^6*T (D00000011112 H):=by
 rw[na5I α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem nm7Q(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000012 (T H)) =
  (1)*z^14*T (D00000000000 H)+(9)*z^13*T (D00000000001 H) +
  (36)*z^12*T (D00000000011 H)+(84)*z^11*T (D00000000111 H) +
  (126)*z^10*T (D00000001111 H)+(126)*z^9*T (D00000011111 H) +
  (84)*z^8*T (D00000111111 H)+(-2)*z^12*T (D00000000002 H) +
  (-18)*z^11*T (D00000000012 H)+(-72)*z^10*T (D00000000112 H) +
  (-168)*z^9*T (D00000001112 H)+(-252)*z^8*T (D00000011112 H) +
  (6)*z^11*T (D00000000003 H)+(54)*z^10*T (D00000000013 H) +
  (216)*z^9*T (D00000000113 H)+(504)*z^8*T (D00000001113 H) +
  (-12)*z^9*T (D00000000023 H)+(-108)*z^8*T (D00000000123 H):=by
 rw[nb28 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem ndm8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000011 (T H)) =
  (1)*z^13*T (D00000000000 H)+(9)*z^12*T (D00000000001 H) +
  (36)*z^11*T (D00000000011 H)+(84)*z^10*T (D00000000111 H) +
  (126)*z^9*T (D00000001111 H)+(126)*z^8*T (D00000011111 H) +
  (84)*z^7*T (D00000111111 H)+(-4)*z^11*T (D00000000002 H) +
  (-36)*z^10*T (D00000000012 H)+(-144)*z^9*T (D00000000112 H) +
  (-336)*z^8*T (D00000001112 H)+(-504)*z^7*T (D00000011112 H) +
  (4)*z^9*T (D00000000022 H)+(36)*z^8*T (D00000000122 H) +
  (144)*z^7*T (D00000001122 H):=by
 rw[na5K α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
 all_goals ring1
private theorem nm7R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00000000111 (T H)) =
  (1)*z^14*T (D00000000000 H)+(8)*z^13*T (D00000000001 H) +
  (28)*z^12*T (D00000000011 H)+(56)*z^11*T (D00000000111 H) +
  (70)*z^10*T (D00000001111 H)+(56)*z^9*T (D00000011111 H) +
  (28)*z^8*T (D00000111111 H)+(-6)*z^12*T (D00000000002 H) +
  (-48)*z^11*T (D00000000012 H)+(-168)*z^10*T (D00000000112 H) +
  (-336)*z^9*T (D00000001112 H)+(-420)*z^8*T (D00000011112 H) +
  (12)*z^10*T (D00000000022 H)+(96)*z^9*T (D00000000122 H) +
  (336)*z^8*T (D00000001122 H)+(-8)*z^8*T (D00000000222 H):=by
 rw[nb29 α β hi ht]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
theorem ndA2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^3*T (D222 H)) =
  ((3)*z^1)*(D113 (T H))+((-1)*z^3)*(D111 (T H))+z^7*((-2)*z^2*T (D000 H) +
  (6)*z^0*T (D002 H)):=by
  rw[ex113 α β hi ht,ex111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P113 h₀) <+|> Rr (P111 h₀) <+|> Ll 7
theorem ndA1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-3)∣T (D123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=3)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^3*T (D123 H)) =
  ((-1)*z^0)*(D222 (T H))+((3)*z^0)*(D123 (T H)) +
  ((3)*z^1)*(D023 (T H))+((3)*z^2)*(D013 (T H)) +
  ((-3)*z^3)*(D012 (T H))+z^7*((-5)*z^2*T (D000 H)+(6)*z^0*T (D002 H) +
  (-3)*z^1*T (D001 H)):=by
  rw[ex222 α β hi ht,ex123 α β hi ht,ex023 α β hi ht,ex013 α β hi ht,ex012 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P222 h₀) <+|> Rr (P123 h₀) <+|> Rr (P023 h₀) <+|> Rr (P013 h₀) <+|> Rr (P012 h₀) <+|> Ll 7
theorem ndA0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D1122 H)) =
  ((4)*z^0)*(D1113 (T H))+((-1)*z^2)*(D1111 (T H)) +
  ((-12)*z^1)*(D0113 (T H))+((-12)*z^2)*(D0013 (T H)) +
  ((6)*z^4)*(D0011 (T H))+z^7*((15)*z^3*T (D0000 H)+(-32)*z^1*T (D0002 H) +
  (24)*z^2*T (D0001 H)+(-48)*z^0*T (D0012 H) +
  (6)*z^1*T (D0011 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht,ex0113 α β hi ht,ex0013 α β hi ht,ex0011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P0113 h₀) <+|> Rr (P0013 h₀) <+|> Rr (P0011 h₀) <+|> Ll 7
theorem ndz6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=16) Dp Dp)
 have eq:(16:Form k)*(z^4*T (D0222 H)) =
  ((2)*z^0)*(D1113 (T H))+((-1)*z^2)*(D1111 (T H))+z^7*((-1)*z^3*T (D0000 H) +
  (4)*z^1*T (D0002 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Ll 7
theorem ndz9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D1113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=6) Dp Dp)
 have eq:(6:Form k)*(z^4*T (D1113 H)) =
  ((-3)*z^1)*(D0023 (T H))+((1)*z^0)*(D0222 (T H)) +
  ((1)*z^4)*(D0002 (T H))+z^7*((1)*z^3*T (D0000 H)+(2)*z^2*T (D0001 H) +
  (-6)*z^0*T (D0003 H)+(-1)*z^0*T (D0111 H)):=by
  rw[ex0023 α β hi ht,ex0222 α β hi ht,ex0002 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0023 h₀) <+|> Rr (P0222 h₀) <+|> Rr (P0002 h₀) <+|> Ll 7
theorem ndz5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D0123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^4*T (D0123 H)) =
  ((-1)*z^0)*(D1113 (T H))+((1)*z^0)*(D0222 (T H)) +
  ((-3)*z^0)*(D0123 (T H))+((1)*z^1)*(D1112 (T H))+z^7*((2)*z^3*T (D0000 H) +
  (-6)*z^1*T (D0002 H)+(2)*z^2*T (D0001 H) +
  (-6)*z^0*T (D0003 H)+(-6)*z^0*T (D0012 H)):=by
  rw[ex1113 α β hi ht,ex0222 α β hi ht,ex0123 α β hi ht,ex1112 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P0222 h₀) <+|> Rr (P0123 h₀) <+|> Rr (P1112 h₀) <+|> Ll 7
theorem ndz8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D11112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^4*T (D11112 H)) =
  ((5)*z^2)*(D00003 (T H))+((-1)*z^0)*(D11111 (T H)) +
  ((5)*z^1)*(D01111 (T H))+((-5)*z^4)*(D00001 (T H)) +
  ((-10)*z^2)*(D00111 (T H))+((10)*z^3)*(D00011 (T H))+z^7*((-4)*z^3*T (D00000 H) +
  (-15)*z^2*T (D00001 H)+(-20)*z^1*T (D00011 H) +
  (-10)*z^0*T (D00111 H)):=by
  rw[ex00003 α β hi ht,ex11111 α β hi ht,ex01111 α β hi ht,ex00001 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00001 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 7
theorem nb32(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^4*T (D01122 H)) =
  ((2)*z^0)*(D11111 (T H))+((-20)*z^1)*(D00013 (T H)) +
  ((-5)*z^1)*(D01111 (T H))+((10)*z^3)*(D00011 (T H))+z^7*((13)*z^3*T (D00000 H) +
  (-20)*z^1*T (D00002 H)+(35)*z^2*T (D00001 H) +
  (30)*z^1*T (D00011 H)+(10)*z^0*T (D00111 H) +
  (-40)*z^0*T (D00012 H)):=by
  rw[ex11111 α β hi ht,ex00013 α β hi ht,ex01111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P11111 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 7
theorem nb30(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^4*T (D00222 H)) =
  ((-1)*z^0)*(D11111 (T H))+((-20)*z^1)*(D00013 (T H)) +
  ((30)*z^0)*(D00113 (T H))+((5)*z^1)*(D01111 (T H)) +
  ((-20)*z^2)*(D00111 (T H))+((10)*z^3)*(D00011 (T H))+z^7*((-4)*z^3*T (D00000 H) +
  (30)*z^1*T (D00002 H)+(5)*z^2*T (D00001 H) +
  (20)*z^1*T (D00011 H)+(10)*z^0*T (D00111 H) +
  (40)*z^0*T (D00012 H)):=by
  rw[ex11111 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P11111 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 7
theorem nb31(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D01113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^4*T (D01113 H)) =
  ((-25)*z^2)*(D00003 (T H))+((-2)*z^0)*(D11111 (T H)) +
  ((-40)*z^0)*(D00023 (T H))+((-10)*z^1)*(D00013 (T H)) +
  ((30)*z^0)*(D00113 (T H))+((15)*z^1)*(D01111 (T H)) +
  ((25)*z^3)*(D00002 (T H))+((-30)*z^2)*(D00111 (T H)) +
  ((20)*z^3)*(D00011 (T H))+((-10)*z^0)*(D01112 (T H)) +
  ((-30)*z^2)*(D00012 (T H))+((30)*z^0)*(D00122 (T H))+z^7*((27)*z^3*T (D00000 H) +
  (115)*z^2*T (D00001 H)+(150)*z^1*T (D00011 H) +
  (60)*z^0*T (D00111 H)+(40)*z^1*T (D00002 H) +
  (-30)*z^0*T (D00003 H)+(60)*z^0*T (D00012 H)):=by
  rw[ex00003 α β hi ht,ex11111 α β hi ht,ex00023 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00002 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht,ex01112 α β hi ht,nb3c α β hi ht,ex00122 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P00012 h₀) <+|> Rr (P00122 h₀) <+|> Ll 7
theorem nb3Z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-4)∣T (D00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=4)
 apply strip_unit (small_unit (n:=432) Dp Dp)
 have eq:(432:Form k)*(z^4*T (D00123 H)) =
  ((2)*z^2)*(D00003 (T H))+((1)*z^0)*(D11111 (T H)) +
  ((20)*z^0)*(D00023 (T H))+((32)*z^1)*(D00013 (T H)) +
  ((-24)*z^0)*(D00113 (T H))+((-9)*z^1)*(D01111 (T H)) +
  ((-2)*z^3)*(D00002 (T H))+((18)*z^2)*(D00111 (T H)) +
  ((-10)*z^3)*(D00011 (T H))+((8)*z^0)*(D01112 (T H)) +
  ((-12)*z^2)*(D00012 (T H))+((-6)*z^0)*(D00122 (T H))+z^7*((-18)*z^3*T (D00000 H) +
  (-65)*z^2*T (D00001 H)+(-78)*z^1*T (D00011 H) +
  (-30)*z^0*T (D00111 H)+(-14)*z^1*T (D00002 H) +
  (-12)*z^0*T (D00003 H)+(-24)*z^0*T (D00012 H)):=by
  rw[ex00003 α β hi ht,ex11111 α β hi ht,ex00023 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00002 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht,ex01112 α β hi ht,nb3c α β hi ht,ex00122 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P00012 h₀) <+|> Rr (P00122 h₀) <+|> Ll 7
theorem ndz7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=1) Dp Dp)
 have eq:(1:Form k)*(z^5*T (D111111 H)) =
  ((-6)*z^2)*(D000003 (T H))+((1)*z^5)*(D000000 (T H))+z^7*((5)*z^4*T (D000000 H) +
  (24)*z^3*T (D000001 H)+(45)*z^2*T (D000011 H) +
  (40)*z^1*T (D000111 H)+(15)*z^0*T (D001111 H)):=by
  rw[naA8 α β hi ht,nbh8 α β hi ht]
  ring1
 rw[Nat.cast_one,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000000 h₀) <+|> Ll 7
theorem ndz4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^5*T (D011112 H)) =
  ((2)*z^2)*(D000003 (T H))+((5)*z^1)*(D000013 (T H)) +
  ((-2)*z^4)*(D000001 (T H))+z^7*((-5)*z^4*T (D000000 H)+(-20)*z^3*T (D000001 H) +
  (-30)*z^2*T (D000011 H)+(-20)*z^1*T (D000111 H) +
  (-5)*z^0*T (D001111 H)+(6)*z^2*T (D000002 H) +
  (20)*z^1*T (D000012 H)+(20)*z^0*T (D000112 H)):=by
  rw[naA8 α β hi ht,naN8 α β hi ht,naL5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P000001 h₀) <+|> Ll 7
theorem ndz2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^5*T (D001122 H)) =
  ((-8)*z^2)*(D000003 (T H))+((-40)*z^1)*(D000013 (T H)) +
  ((6)*z^0)*(D011111 (T H))+((40)*z^0)*(D000113 (T H)) +
  ((8)*z^4)*(D000001 (T H))+((-15)*z^1)*(D001111 (T H))+z^7*((9)*z^4*T (D000000 H) +
  (64)*z^3*T (D000001 H)+(135)*z^2*T (D000011 H) +
  (120)*z^1*T (D000111 H)+(40)*z^0*T (D001111 H) +
  (36)*z^2*T (D000002 H)+(60)*z^1*T (D000012 H) +
  (40)*z^0*T (D000112 H)+(-40)*z^0*T (D000022 H)):=by
  rw[naA8 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Ll 7
theorem ndy8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^5*T (D000222 H)) =
  ((2)*z^2)*(D000003 (T H))+((10)*z^1)*(D000013 (T H)) +
  ((-3)*z^0)*(D011111 (T H))+((-10)*z^0)*(D000113 (T H)) +
  ((-2)*z^4)*(D000001 (T H))+((5)*z^1)*(D001111 (T H))+z^7*((-2)*z^4*T (D000000 H) +
  (-17)*z^3*T (D000001 H)+(-35)*z^2*T (D000011 H) +
  (-30)*z^1*T (D000111 H)+(-10)*z^0*T (D001111 H) +
  (-14)*z^2*T (D000002 H)+(-10)*z^1*T (D000012 H) +
  (40)*z^0*T (D000022 H)):=by
  rw[naA8 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Ll 7
theorem ndz1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=60) Dp Dp)
 have eq:(60:Form k)*(z^5*T (D001113 H)) =
  ((-3)*z^2)*(D000003 (T H))+((-5)*z^0)*(D000023 (T H)) +
  ((3)*z^3)*(D000002 (T H))+z^7*((5)*z^4*T (D000000 H)+(20)*z^3*T (D000001 H) +
  (30)*z^2*T (D000011 H)+(20)*z^1*T (D000111 H) +
  (5)*z^0*T (D001111 H)+(12)*z^1*T (D000003 H) +
  (30)*z^0*T (D000013 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,na13 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000002 h₀) <+|> Ll 7
theorem ndy7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have eq:(720:Form k)*(z^5*T (D000123 H)) =
  ((-4)*z^2)*(D000003 (T H))+((25)*z^0)*(D000023 (T H)) +
  ((20)*z^1)*(D000013 (T H))+((3)*z^0)*(D011111 (T H)) +
  ((10)*z^0)*(D000113 (T H))+((2)*z^3)*(D000002 (T H)) +
  ((2)*z^4)*(D000001 (T H))+((-10)*z^1)*(D001111 (T H)) +
  ((-30)*z^2)*(D000012 (T H))+((10)*z^0)*(D001112 (T H))+z^7*((-28)*z^4*T (D000000 H) +
  (-93)*z^3*T (D000001 H)+(-120)*z^2*T (D000011 H) +
  (-70)*z^1*T (D000111 H)+(-15)*z^0*T (D001111 H) +
  (-42)*z^1*T (D000003 H)+(-60)*z^0*T (D000013 H) +
  (34)*z^2*T (D000002 H)+(50)*z^1*T (D000012 H) +
  (20)*z^0*T (D000112 H)+(-40)*z^0*T (D000022 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,na13 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,nbi6 α β hi ht,nb3e α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000002 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000012 h₀) <+|> Rr (P001112 h₀) <+|> Ll 7
theorem ndz3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=7) Dp Dp)
 have eq:(7:Form k)*(z^5*T (D0111111 H)) =
  ((-7)*z^1)*(D0000003 (T H))+((2)*z^4)*(D0000000 (T H))+z^7*((5)*z^4*T (D0000000 H) +
  (28)*z^3*T (D0000001 H)+(63)*z^2*T (D0000011 H) +
  (70)*z^1*T (D0000111 H)+(35)*z^0*T (D0001111 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Ll 7
theorem ndz0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^5*T (D0011112 H)) =
  ((7)*z^1)*(D0000003 (T H))+((2)*z^4)*(D0000000 (T H)) +
  ((42)*z^0)*(D0000013 (T H))+((-21)*z^3)*(D0000001 (T H))+z^7*((-30)*z^4*T (D0000000 H) +
  (-140)*z^3*T (D0000001 H)+(-252)*z^2*T (D0000011 H) +
  (-210)*z^1*T (D0000111 H)+(-70)*z^0*T (D0001111 H) +
  (42)*z^2*T (D0000002 H)+(168)*z^1*T (D0000012 H) +
  (210)*z^0*T (D0000112 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Ll 7
theorem nb3Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^5*T (D0001122 H)) =
  ((42)*z^1)*(D0000003 (T H))+((4)*z^4)*(D0000000 (T H)) +
  ((-126)*z^0)*(D0000013 (T H))+((-70)*z^3)*(D0000001 (T H)) +
  ((210)*z^2)*(D0000011 (T H))+((35)*z^0)*(D0001111 (T H)) +
  ((-140)*z^1)*(D0000111 (T H))+z^7*((45)*z^4*T (D0000000 H)+(175)*z^3*T (D0000001 H) +
  (231)*z^2*T (D0000011 H)+(105)*z^1*T (D0000111 H) +
  (-112)*z^2*T (D0000002 H)+(-420)*z^1*T (D0000012 H) +
  (-420)*z^0*T (D0000112 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Ll 7
theorem nb3W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^5*T (D0000222 H)) =
  ((-21)*z^1)*(D0000003 (T H))+((-4)*z^4)*(D0000000 (T H)) +
  ((42)*z^0)*(D0000013 (T H))+((49)*z^3)*(D0000001 (T H)) +
  ((-126)*z^2)*(D0000011 (T H))+((-35)*z^0)*(D0001111 (T H)) +
  ((105)*z^1)*(D0000111 (T H))+z^7*((-10)*z^4*T (D0000000 H)+(-35)*z^3*T (D0000001 H) +
  (-21)*z^2*T (D0000011 H)+(35)*z^1*T (D0000111 H) +
  (35)*z^0*T (D0001111 H)+(28)*z^2*T (D0000002 H) +
  (168)*z^1*T (D0000012 H)+(210)*z^0*T (D0000112 H) +
  (84)*z^0*T (D0000022 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Ll 7
theorem nb3X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^5*T (D0001113 H)) =
  ((-21)*z^1)*(D0000003 (T H))+((-1)*z^4)*(D0000000 (T H)) +
  ((28)*z^2)*(D0000002 (T H))+((-21)*z^0)*(D0000022 (T H))+z^7*((15)*z^4*T (D0000000 H) +
  (70)*z^3*T (D0000001 H)+(126)*z^2*T (D0000011 H) +
  (105)*z^1*T (D0000111 H)+(35)*z^0*T (D0001111 H) +
  (84)*z^1*T (D0000003 H)+(252)*z^0*T (D0000013 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na2U α β hi ht,na0L α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000002 h₀) <+|> Rr (P0000022 h₀) <+|> Ll 7
theorem nb3V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (D0000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=2520) Dp Dp)
 have eq:(2520:Form k)*(z^5*T (D0000123 H)) =
  ((-28)*z^1)*(D0000003 (T H))+((2)*z^4)*(D0000000 (T H)) +
  ((84)*z^0)*(D0000013 (T H))+((42)*z^2)*(D0000002 (T H)) +
  ((-28)*z^3)*(D0000001 (T H))+((42)*z^0)*(D0000022 (T H)) +
  ((126)*z^2)*(D0000011 (T H))+((35)*z^0)*(D0001111 (T H)) +
  ((-140)*z^1)*(D0000111 (T H))+((-210)*z^1)*(D0000012 (T H)) +
  ((105)*z^0)*(D0000112 (T H))+z^7*((-30)*z^4*T (D0000000 H)+(-105)*z^3*T (D0000001 H) +
  (-147)*z^2*T (D0000011 H)+(-105)*z^1*T (D0000111 H) +
  (-35)*z^0*T (D0001111 H)+(56)*z^2*T (D0000002 H) +
  (84)*z^1*T (D0000012 H)+(-126)*z^1*T (D0000003 H) +
  (-252)*z^0*T (D0000013 H)+(-84)*z^0*T (D0000022 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,na2U α β hi ht,naL4 α β hi ht,na0L α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht,nbi3 α β hi ht,nbi5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000002 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000022 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Rr (P0000012 h₀) <+|> Rr (P0000112 h₀) <+|> Ll 7
theorem ndy9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=7) Dp Dp)
 have eq:(7:Form k)*(z^6*T (D00111111 H)) =
  ((1)*z^1)*(D00000003 (T H))+z^7*((-1)*z^5*T (D00000000 H)+(-7)*z^4*T (D00000001 H) +
  (-21)*z^3*T (D00000011 H)+(-35)*z^2*T (D00000111 H) +
  (-35)*z^1*T (D00001111 H)+(-21)*z^0*T (D00011111 H)):=by
  rw[naH7 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Ll 7
theorem ndy6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^6*T (D00011112 H)) =
  ((1)*z^1)*(D00000003 (T H))+((-7)*z^0)*(D00000013 (T H))+z^7*((6)*z^5*T (D00000000 H) +
  (35)*z^4*T (D00000001 H)+(84)*z^3*T (D00000011 H) +
  (105)*z^2*T (D00000111 H)+(70)*z^1*T (D00001111 H) +
  (21)*z^0*T (D00011111 H)+(-14)*z^3*T (D00000002 H) +
  (-84)*z^2*T (D00000012 H)+(-210)*z^1*T (D00000112 H) +
  (-280)*z^0*T (D00001112 H)):=by
  rw[naH7 α β hi ht,naN7 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000013 h₀) <+|> Ll 7
theorem ndy4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=420) Dp Dp)
 have eq:(420:Form k)*(z^6*T (D00001122 H)) =
  ((1)*z^1)*(D00000003 (T H))+((-14)*z^0)*(D00000013 (T H)) +
  ((7)*z^2)*(D00000011 (T H))+z^7*((6)*z^5*T (D00000000 H)+(35)*z^4*T (D00000001 H) +
  (84)*z^3*T (D00000011 H)+(105)*z^2*T (D00000111 H) +
  (70)*z^1*T (D00001111 H)+(21)*z^0*T (D00011111 H) +
  (-28)*z^1*T (D00000022 H)+(-168)*z^0*T (D00000122 H)):=by
  rw[naH7 α β hi ht,naN7 α β hi ht,na0K α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000011 h₀) <+|> Ll 7
theorem ndy1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=56) Dp Dp)
 have eq:(56:Form k)*(z^6*T (D00000222 H)) =
  ((1)*z^1)*(D00000003 (T H))+((-21)*z^0)*(D00000013 (T H)) +
  ((14)*z^2)*(D00000011 (T H))+((-7)*z^1)*(D00000111 (T H))+z^7*((13)*z^5*T (D00000000 H) +
  (70)*z^4*T (D00000001 H)+(154)*z^3*T (D00000011 H) +
  (175)*z^2*T (D00000111 H)+(105)*z^1*T (D00001111 H) +
  (28)*z^0*T (D00011111 H)+(-28)*z^3*T (D00000002 H) +
  (-126)*z^2*T (D00000012 H)+(-210)*z^1*T (D00000112 H) +
  (-140)*z^0*T (D00001112 H)+(28)*z^1*T (D00000022 H) +
  (84)*z^0*T (D00000122 H)):=by
  rw[naH7 α β hi ht,naN7 α β hi ht,na0K α β hi ht,na5L α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00000111 h₀) <+|> Ll 7
theorem ndy3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^6*T (D00001113 H)) =
  ((-1)*z^1)*(D00000003 (T H))+((1)*z^2)*(D00000002 (T H))+z^7*((-6)*z^2*T (D00000003 H) +
  (-42)*z^1*T (D00000013 H)+(-126)*z^0*T (D00000113 H)):=by
  rw[naH7 α β hi ht,na12 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000002 h₀) <+|> Ll 7
theorem ndy0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D00000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have eq:(504:Form k)*(z^6*T (D00000123 H)) =
  ((-4)*z^1)*(D00000003 (T H))+((7)*z^0)*(D00000013 (T H)) +
  ((4)*z^2)*(D00000002 (T H))+((-7)*z^1)*(D00000012 (T H))+z^7*((18)*z^2*T (D00000003 H) +
  (84)*z^1*T (D00000013 H)+(126)*z^0*T (D00000113 H) +
  (-84)*z^0*T (D00000023 H)):=by
  rw[naH7 α β hi ht,naN7 α β hi ht,na12 α β hi ht,nbi2 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000002 h₀) <+|> Rr (P00000012 h₀) <+|> Ll 7
theorem ndy5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=28) Dp Dp)
 have eq:(28:Form k)*(z^6*T (D000111111 H)) =
  ((1)*z^0)*(D000000003 (T H))+z^7*((-1)*z^5*T (D000000000 H)+(-8)*z^4*T (D000000001 H) +
  (-28)*z^3*T (D000000011 H)+(-56)*z^2*T (D000000111 H) +
  (-70)*z^1*T (D000001111 H)+(-56)*z^0*T (D000011111 H)):=by
  rw[naA6 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Ll 7
theorem ndy2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=140) Dp Dp)
 have eq:(140:Form k)*(z^6*T (D000011112 H)) =
  ((1)*z^0)*(D000000003 (T H))+((-1)*z^2)*(D000000001 (T H))+z^7*((-2)*z^3*T (D000000002 H) +
  (-16)*z^2*T (D000000012 H)+(-56)*z^1*T (D000000112 H) +
  (-112)*z^0*T (D000001112 H)):=by
  rw[naA6 α β hi ht,naZ9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000001 h₀) <+|> Ll 7
theorem nb3U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^6*T (D000001122 H)) =
  ((3)*z^0)*(D000000003 (T H))+((-4)*z^2)*(D000000001 (T H)) +
  ((4)*z^1)*(D000000011 (T H))+z^7*((-3)*z^5*T (D000000000 H)+(-20)*z^4*T (D000000001 H) +
  (-56)*z^3*T (D000000011 H)+(-84)*z^2*T (D000000111 H) +
  (-70)*z^1*T (D000001111 H)+(-28)*z^0*T (D000011111 H) +
  (8)*z^3*T (D000000002 H)+(48)*z^2*T (D000000012 H) +
  (112)*z^1*T (D000000112 H)+(112)*z^0*T (D000001112 H) +
  (-16)*z^1*T (D000000022 H)+(-112)*z^0*T (D000000122 H)):=by
  rw[naA6 α β hi ht,naZ9 α β hi ht,na0J α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Ll 7
theorem nb3S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=112) Dp Dp)
 have eq:(112:Form k)*(z^6*T (D000000222 H)) =
  ((14)*z^0)*(D000000003 (T H))+((-21)*z^2)*(D000000001 (T H)) +
  ((30)*z^1)*(D000000011 (T H))+((-14)*z^0)*(D000000111 (T H))+z^7*((-9)*z^5*T (D000000000 H) +
  (-70)*z^4*T (D000000001 H)+(-224)*z^3*T (D000000011 H) +
  (-378)*z^2*T (D000000111 H)+(-350)*z^1*T (D000001111 H) +
  (-154)*z^0*T (D000011111 H)+(-6)*z^3*T (D000000002 H) +
  (84)*z^1*T (D000000112 H)+(168)*z^0*T (D000001112 H) +
  (48)*z^1*T (D000000022 H)+(168)*z^0*T (D000000122 H)):=by
  rw[naA6 α β hi ht,naZ9 α β hi ht,na0J α β hi ht,na2T α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Ll 7
theorem nb3T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^6*T (D000001113 H)) =
  ((-1)*z^0)*(D000000003 (T H))+((1)*z^1)*(D000000002 (T H))+z^7*((-6)*z^2*T (D000000003 H) +
  (-48)*z^1*T (D000000013 H)+(-168)*z^0*T (D000000113 H)):=by
  rw[naA6 α β hi ht,na11 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000002 h₀) <+|> Ll 7
theorem nb3R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 7-6)∣T (D000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=6)
 apply strip_unit (small_unit (n:=672) Dp Dp)
 have eq:(672:Form k)*(z^6*T (D000000123 H)) =
  ((-7)*z^0)*(D000000003 (T H))+((5)*z^1)*(D000000002 (T H)) +
  ((4)*z^2)*(D000000001 (T H))+((-8)*z^0)*(D000000012 (T H))+z^7*((6)*z^5*T (D000000000 H) +
  (40)*z^4*T (D000000001 H)+(112)*z^3*T (D000000011 H) +
  (168)*z^2*T (D000000111 H)+(140)*z^1*T (D000001111 H) +
  (56)*z^0*T (D000011111 H)+(18)*z^2*T (D000000003 H) +
  (96)*z^1*T (D000000013 H)+(168)*z^0*T (D000000113 H) +
  (-8)*z^3*T (D000000002 H)+(-48)*z^2*T (D000000012 H) +
  (-112)*z^1*T (D000000112 H)+(-112)*z^0*T (D000001112 H) +
  (-96)*z^0*T (D000000023 H)):=by
  rw[naA6 α β hi ht,na11 α β hi ht,naZ9 α β hi ht,nbi1 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000012 h₀) <+|> Ll 7
theorem force8_222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^4*T (D222 H)) =
  ((3)*z^2)*(D113 (T H))+((-1)*z^4)*(D111 (T H))+z^8*((-2)*z^2*T (D000 H) +
  (6)*z^0*T (D002 H)):=by
  rw[ex113 α β hi ht,ex111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P113 h₀) <+|> Rr (P111 h₀) <+|> Ll 8
theorem nb4u(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D123 H)) =
  ((-1)*z^0)*(D223 (T H))+((2)*z^1)*(D123 (T H)) +
  ((2)*z^2)*(D023 (T H))+((2)*z^3)*(D013 (T H)) +
  ((-2)*z^4)*(D012 (T H))+z^8*((-3)*z^2*T (D000 H)+(4)*z^0*T (D002 H) +
  (-2)*z^1*T (D001 H)):=by
  rw[ex223 α β hi ht,ex123 α β hi ht,ex023 α β hi ht,ex013 α β hi ht,ex012 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P223 h₀) <+|> Rr (P123 h₀) <+|> Rr (P023 h₀) <+|> Rr (P013 h₀) <+|> Rr (P012 h₀) <+|> Ll 8
theorem nb4t(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D1122 H)) =
  ((-4)*z^0)*(D1113 (T H))+((3)*z^2)*(D1111 (T H)) +
  ((12)*z^1)*(D0113 (T H))+((-12)*z^2)*(D0013 (T H)) +
  ((-8)*z^3)*(D0111 (T H))+((6)*z^4)*(D0011 (T H))+z^8*((3)*z^2*T (D0000 H) +
  (8)*z^1*T (D0001 H)+(6)*z^0*T (D0011 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht,ex0113 α β hi ht,ex0013 α β hi ht,ex0111 α β hi ht,ex0011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P0113 h₀) <+|> Rr (P0013 h₀) <+|> Rr (P0111 h₀) <+|> Rr (P0011 h₀) <+|> Ll 8
theorem nb4p(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=16) Dp Dp)
 have eq:(16:Form k)*(z^4*T (D0222 H)) =
  ((2)*z^0)*(D1113 (T H))+((-1)*z^2)*(D1111 (T H))+z^8*((-1)*z^2*T (D0000 H) +
  (4)*z^0*T (D0002 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Ll 8
theorem nb4s(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D1113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D1113 H)) =
  ((-4)*z^0)*(D1113 (T H))+((-4)*z^3)*(D0003 (T H)) +
  ((-1)*z^2)*(D1111 (T H))+((-12)*z^1)*(D0023 (T H)) +
  ((4)*z^0)*(D0222 (T H))+((8)*z^1)*(D1112 (T H)) +
  ((4)*z^4)*(D0002 (T H))+((-6)*z^0)*(D1122 (T H))+z^8*((11)*z^2*T (D0000 H) +
  (-8)*z^0*T (D0002 H)+(20)*z^1*T (D0001 H) +
  (12)*z^0*T (D0011 H)):=by
  rw[ex1113 α β hi ht,ex0003 α β hi ht,ex1111 α β hi ht,ex0023 α β hi ht,ex0222 α β hi ht,ex1112 α β hi ht,ex0002 α β hi ht,ex1122 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P0003 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P0023 h₀) <+|> Rr (P0222 h₀) <+|> Rr (P1112 h₀) <+|> Rr (P0002 h₀) <+|> Rr (P1122 h₀) <+|> Ll 8
theorem nb4o(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-4)∣T (D0123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=4)
 apply strip_unit (small_unit (n:=144) Dp Dp)
 have eq:(144:Form k)*(z^4*T (D0123 H)) =
  ((-12)*z^0)*(D1113 (T H))+((1)*z^2)*(D1111 (T H)) +
  ((12)*z^1)*(D0113 (T H))+((4)*z^0)*(D0222 (T H)) +
  ((-12)*z^0)*(D0123 (T H))+((12)*z^1)*(D1112 (T H)) +
  ((-4)*z^3)*(D0111 (T H))+((-6)*z^0)*(D1122 (T H))+z^8*((5)*z^2*T (D0000 H) +
  (-16)*z^0*T (D0002 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht,ex0113 α β hi ht,ex0222 α β hi ht,ex0123 α β hi ht,ex1112 α β hi ht,ex0111 α β hi ht,ex1122 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P0113 h₀) <+|> Rr (P0222 h₀) <+|> Rr (P0123 h₀) <+|> Rr (P1112 h₀) <+|> Rr (P0111 h₀) <+|> Rr (P1122 h₀) <+|> Ll 8
theorem nb4r(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D11112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^5*T (D11112 H)) =
  ((1)*z^3)*(D00003 (T H))+((2)*z^0)*(D01113 (T H)) +
  ((4)*z^2)*(D00013 (T H))+((-6)*z^1)*(D00113 (T H)) +
  ((-1)*z^2)*(D01111 (T H))+((-1)*z^5)*(D00001 (T H)) +
  ((2)*z^3)*(D00111 (T H))+z^8*((-1)*z^3*T (D00000 H)+(-5)*z^2*T (D00001 H) +
  (-8)*z^1*T (D00011 H)+(-4)*z^0*T (D00111 H) +
  (-2)*z^1*T (D00002 H)+(-4)*z^0*T (D00012 H)):=by
  rw[ex00003 α β hi ht,ex01113 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00001 α β hi ht,ex00111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00003 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00001 h₀) <+|> Rr (P00111 h₀) <+|> Ll 8
theorem nb4n(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^5*T (D01122 H)) =
  ((3)*z^1)*(D11111 (T H))+((10)*z^0)*(D01113 (T H)) +
  ((-30)*z^1)*(D00113 (T H))+((-15)*z^2)*(D01111 (T H)) +
  ((20)*z^3)*(D00111 (T H))+z^8*((12)*z^3*T (D00000 H)+(-30)*z^1*T (D00002 H) +
  (25)*z^2*T (D00001 H)+(-60)*z^0*T (D00012 H) +
  (10)*z^1*T (D00011 H)):=by
  rw[ex11111 α β hi ht,ex01113 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P11111 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00111 h₀) <+|> Ll 8
theorem nb4j(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=16) Dp Dp)
 have eq:(16:Form k)*(z^5*T (D00222 H)) =
  ((2)*z^0)*(D01113 (T H))+((-1)*z^2)*(D01111 (T H))+z^8*((-1)*z^3*T (D00000 H) +
  (-1)*z^2*T (D00001 H)+(4)*z^1*T (D00002 H) +
  (4)*z^0*T (D00012 H)):=by
  rw[ex01113 α β hi ht,ex01111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P01113 h₀) <+|> Rr (P01111 h₀) <+|> Ll 8
theorem nb4m(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D01113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^5*T (D01113 H)) =
  ((-3)*z^3)*(D00003 (T H))+((-8)*z^1)*(D00023 (T H)) +
  ((3)*z^4)*(D00002 (T H))+((2)*z^0)*(D00222 (T H))+z^8*((6)*z^3*T (D00000 H) +
  (20)*z^2*T (D00001 H)+(22)*z^1*T (D00011 H) +
  (8)*z^0*T (D00111 H)+(-6)*z^0*T (D00003 H)):=by
  rw[ex00003 α β hi ht,ex00023 α β hi ht,ex00002 α β hi ht,ex00222 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00003 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00222 h₀) <+|> Ll 8
theorem nb4i(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 have eq:(1440:Form k)*(z^5*T (D00123 H)) =
  ((-9)*z^1)*(D11111 (T H))+((-50)*z^0)*(D01113 (T H)) +
  ((60)*z^1)*(D00113 (T H))+((15)*z^0)*(D11112 (T H)) +
  ((25)*z^2)*(D01111 (T H))+((20)*z^0)*(D00222 (T H)) +
  ((-60)*z^0)*(D00123 (T H))+((-20)*z^3)*(D00111 (T H))+z^8*((19)*z^3*T (D00000 H) +
  (-70)*z^1*T (D00002 H)+(25)*z^2*T (D00001 H) +
  (-100)*z^0*T (D00012 H)+(-90)*z^0*T (D00003 H)):=by
  rw[ex11111 α β hi ht,ex01113 α β hi ht,ex00113 α β hi ht,ex11112 α β hi ht,ex01111 α β hi ht,ex00222 α β hi ht,ex00123 α β hi ht,ex00111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P11111 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P11112 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00111 h₀) <+|> Ll 8
theorem nb4q(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=1) Dp Dp)
 have eq:(1:Form k)*(z^5*T (D111111 H)) =
  ((-6)*z^2)*(D000003 (T H))+((1)*z^5)*(D000000 (T H)) +
  ((30)*z^0)*(D000023 (T H))+((-15)*z^1)*(D000022 (T H))+z^8*((-10)*z^3*T (D000000 H) +
  (-36)*z^2*T (D000001 H)+(-45)*z^1*T (D000011 H) +
  (-20)*z^0*T (D000111 H)):=by
  rw[naA8 α β hi ht,nbh8 α β hi ht,naX4 α β hi ht,na2X α β hi ht]
  ring1
 rw[Nat.cast_one,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000000 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000022 h₀) <+|> Ll 8
theorem nb4l(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^5*T (D011112 H)) =
  ((5)*z^2)*(D000003 (T H))+((-20)*z^0)*(D000023 (T H)) +
  ((-1)*z^0)*(D011111 (T H))+((-5)*z^4)*(D000001 (T H)) +
  ((5)*z^1)*(D001111 (T H))+((10)*z^1)*(D000022 (T H)) +
  ((10)*z^3)*(D000011 (T H))+((-10)*z^2)*(D000111 (T H))+z^8*((6)*z^3*T (D000000 H) +
  (21)*z^2*T (D000001 H)+(25)*z^1*T (D000011 H) +
  (10)*z^0*T (D000111 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,naO0 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,na2X α β hi ht,na2V α β hi ht,na2Z α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000022 h₀) <+|> Rr (P000011 h₀) <+|> Rr (P000111 h₀) <+|> Ll 8
theorem nbl1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^5*T (D001122 H)) =
  ((-6)*z^2)*(D000003 (T H))+((40)*z^0)*(D000023 (T H)) +
  ((-10)*z^1)*(D000013 (T H))+((4)*z^0)*(D011111 (T H)) +
  ((6)*z^4)*(D000001 (T H))+((-15)*z^1)*(D001111 (T H)) +
  ((-20)*z^1)*(D000022 (T H))+((-10)*z^3)*(D000011 (T H)) +
  ((20)*z^2)*(D000111 (T H))+z^8*((-9)*z^3*T (D000000 H)+(-34)*z^2*T (D000001 H) +
  (-45)*z^1*T (D000011 H)+(-20)*z^0*T (D000111 H) +
  (-8)*z^1*T (D000002 H)+(-20)*z^0*T (D000012 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,na2X α β hi ht,na2V α β hi ht,na2Z α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000022 h₀) <+|> Rr (P000011 h₀) <+|> Rr (P000111 h₀) <+|> Ll 8
theorem force8_000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^5*T (D000222 H)) =
  ((6)*z^2)*(D000003 (T H))+((-30)*z^1)*(D000013 (T H)) +
  ((-3)*z^0)*(D011111 (T H))+((30)*z^0)*(D000113 (T H)) +
  ((-6)*z^4)*(D000001 (T H))+((15)*z^1)*(D001111 (T H)) +
  ((30)*z^3)*(D000011 (T H))+((-40)*z^2)*(D000111 (T H))+z^8*((-2)*z^3*T (D000000 H) +
  (3)*z^2*T (D000001 H)+(15)*z^1*T (D000011 H) +
  (10)*z^0*T (D000111 H)+(18)*z^1*T (D000002 H) +
  (30)*z^0*T (D000012 H)):=by
  rw[naA8 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,na2V α β hi ht,na2Z α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000011 h₀) <+|> Rr (P000111 h₀) <+|> Ll 8
theorem nbl0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=240) Dp Dp)
 have eq:(240:Form k)*(z^5*T (D001113 H)) =
  ((-19)*z^2)*(D000003 (T H))+((55)*z^0)*(D000023 (T H)) +
  ((-25)*z^1)*(D000013 (T H))+((-5)*z^0)*(D011111 (T H)) +
  ((30)*z^0)*(D000113 (T H))+((28)*z^3)*(D000002 (T H)) +
  ((-9)*z^4)*(D000001 (T H))+((30)*z^1)*(D001111 (T H)) +
  ((-50)*z^1)*(D000022 (T H))+((50)*z^3)*(D000011 (T H)) +
  ((-60)*z^2)*(D000111 (T H))+((-30)*z^2)*(D000012 (T H)) +
  ((-10)*z^0)*(D001112 (T H))+((30)*z^0)*(D000122 (T H))+z^8*((-15)*z^3*T (D000000 H) +
  (-35)*z^2*T (D000001 H)+(-20)*z^1*T (D000011 H) +
  (-18)*z^0*T (D000003 H)+(22)*z^1*T (D000002 H) +
  (40)*z^0*T (D000012 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,na13 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,na2X α β hi ht,na2V α β hi ht,na2Z α β hi ht,nbi6 α β hi ht,nb3e α β hi ht,nb3d α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000002 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000022 h₀) <+|> Rr (P000011 h₀) <+|> Rr (P000111 h₀) <+|> Rr (P000012 h₀) <+|> Rr (P001112 h₀) <+|> Rr (P000122 h₀) <+|> Ll 8
theorem nbk9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-5)∣T (D000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=5)
 apply strip_unit (small_unit (n:=480) Dp Dp)
 have eq:(480:Form k)*(z^5*T (D000123 H)) =
  ((-1)*z^2)*(D000003 (T H))+((-35)*z^0)*(D000023 (T H)) +
  ((45)*z^1)*(D000013 (T H))+((3)*z^0)*(D011111 (T H)) +
  ((-30)*z^0)*(D000113 (T H))+((-4)*z^3)*(D000002 (T H)) +
  ((5)*z^4)*(D000001 (T H))+((-20)*z^1)*(D001111 (T H)) +
  ((30)*z^1)*(D000022 (T H))+((-30)*z^3)*(D000011 (T H)) +
  ((40)*z^2)*(D000111 (T H))+((-10)*z^2)*(D000012 (T H)) +
  ((10)*z^0)*(D001112 (T H))+((-10)*z^0)*(D000122 (T H))+z^8*((7)*z^3*T (D000000 H) +
  (17)*z^2*T (D000001 H)+(10)*z^1*T (D000011 H) +
  (-6)*z^0*T (D000003 H)+(-10)*z^1*T (D000002 H) +
  (-20)*z^0*T (D000012 H)):=by
  rw[naA8 α β hi ht,naX4 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,na13 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,na2X α β hi ht,na2V α β hi ht,na2Z α β hi ht,nbi6 α β hi ht,nb3e α β hi ht,nb3d α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000002 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000022 h₀) <+|> Rr (P000011 h₀) <+|> Rr (P000111 h₀) <+|> Rr (P000012 h₀) <+|> Rr (P001112 h₀) <+|> Rr (P000122 h₀) <+|> Ll 8
theorem nb4k(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=7) Dp Dp)
 have eq:(7:Form k)*(z^6*T (D0111111 H)) =
  ((-7)*z^2)*(D0000003 (T H))+((2)*z^5)*(D0000000 (T H))+z^8*((5)*z^4*T (D0000000 H) +
  (28)*z^3*T (D0000001 H)+(63)*z^2*T (D0000011 H) +
  (70)*z^1*T (D0000111 H)+(35)*z^0*T (D0001111 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Ll 8
theorem nb4h(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^6*T (D0011112 H)) =
  ((7)*z^2)*(D0000003 (T H))+((2)*z^5)*(D0000000 (T H)) +
  ((42)*z^1)*(D0000013 (T H))+((-21)*z^4)*(D0000001 (T H))+z^8*((-30)*z^4*T (D0000000 H) +
  (-140)*z^3*T (D0000001 H)+(-252)*z^2*T (D0000011 H) +
  (-210)*z^1*T (D0000111 H)+(-70)*z^0*T (D0001111 H) +
  (42)*z^2*T (D0000002 H)+(168)*z^1*T (D0000012 H) +
  (210)*z^0*T (D0000112 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Ll 8
theorem nb4f(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (D0001122 H)) =
  ((14)*z^2)*(D0000003 (T H))+((4)*z^5)*(D0000000 (T H)) +
  ((-42)*z^4)*(D0000001 (T H))+((-105)*z^0)*(D0000113 (T H)) +
  ((84)*z^3)*(D0000011 (T H))+z^8*((45)*z^4*T (D0000000 H)+(140)*z^3*T (D0000001 H) +
  (126)*z^2*T (D0000011 H)+(-35)*z^0*T (D0001111 H) +
  (-168)*z^2*T (D0000002 H)+(-504)*z^1*T (D0000012 H) +
  (-420)*z^0*T (D0000112 H)+(84)*z^0*T (D0000022 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naL4 α β hi ht,na2W α β hi ht,naU5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000113 h₀) <+|> Rr (P0000011 h₀) <+|> Ll 8
theorem nb4b(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 have eq:(1680:Form k)*(z^6*T (D0000222 H)) =
  ((-14)*z^2)*(D0000003 (T H))+((-16)*z^5)*(D0000000 (T H)) +
  ((-168)*z^1)*(D0000013 (T H))+((126)*z^4)*(D0000001 (T H)) +
  ((315)*z^0)*(D0000113 (T H))+((-21)*z^0)*(D0011111 (T H)) +
  ((-168)*z^3)*(D0000011 (T H))+z^8*((-54)*z^4*T (D0000000 H)+(-98)*z^3*T (D0000001 H) +
  (147)*z^2*T (D0000011 H)+(420)*z^1*T (D0000111 H) +
  (245)*z^0*T (D0001111 H)+(294)*z^2*T (D0000002 H) +
  (1092)*z^1*T (D0000012 H)+(1050)*z^0*T (D0000112 H) +
  (252)*z^0*T (D0000022 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,na2W α β hi ht,na14 α β hi ht,naU5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000113 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000011 h₀) <+|> Ll 8
theorem nb4e(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=420) Dp Dp)
 have eq:(420:Form k)*(z^6*T (D0001113 H)) =
  ((-7)*z^2)*(D0000003 (T H))+((-1)*z^5)*(D0000000 (T H)) +
  ((-21)*z^0)*(D0000023 (T H))+((14)*z^3)*(D0000002 (T H))+z^8*((15)*z^4*T (D0000000 H) +
  (70)*z^3*T (D0000001 H)+(126)*z^2*T (D0000011 H) +
  (105)*z^1*T (D0000111 H)+(35)*z^0*T (D0001111 H) +
  (42)*z^1*T (D0000003 H)+(126)*z^0*T (D0000013 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,na2U α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000002 h₀) <+|> Ll 8
theorem nb4a(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D0000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (D0000123 H)) =
  ((-21)*z^2)*(D0000003 (T H))+((-2)*z^5)*(D0000000 (T H)) +
  ((-14)*z^0)*(D0000023 (T H))+((42)*z^1)*(D0000013 (T H)) +
  ((28)*z^3)*(D0000002 (T H))+((7)*z^4)*(D0000001 (T H)) +
  ((-70)*z^2)*(D0000012 (T H))+((35)*z^0)*(D0000122 (T H))+z^8*((-5)*z^4*T (D0000000 H) +
  (42)*z^2*T (D0000011 H)+(70)*z^1*T (D0000111 H) +
  (35)*z^0*T (D0001111 H)+(-84)*z^1*T (D0000003 H) +
  (-168)*z^0*T (D0000013 H)+(28)*z^2*T (D0000002 H) +
  (84)*z^1*T (D0000012 H)+(70)*z^0*T (D0000112 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,naQ2 α β hi ht,na2U α β hi ht,naL4 α β hi ht,nbi3 α β hi ht,nbi7 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000002 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000012 h₀) <+|> Rr (P0000122 h₀) <+|> Ll 8
theorem nb4g(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=28) Dp Dp)
 have eq:(28:Form k)*(z^6*T (D00111111 H)) =
  ((-8)*z^1)*(D00000003 (T H))+((3)*z^4)*(D00000000 (T H))+z^8*((5)*z^4*T (D00000000 H) +
  (32)*z^3*T (D00000001 H)+(84)*z^2*T (D00000011 H) +
  (112)*z^1*T (D00000111 H)+(70)*z^0*T (D00001111 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Ll 8
theorem nb4d(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^6*T (D00011112 H)) =
  ((3)*z^4)*(D00000000 (T H))+((28)*z^0)*(D00000013 (T H)) +
  ((-16)*z^3)*(D00000001 (T H))+z^8*((-15)*z^4*T (D00000000 H)+(-80)*z^3*T (D00000001 H) +
  (-168)*z^2*T (D00000011 H)+(-168)*z^1*T (D00000111 H) +
  (-70)*z^0*T (D00001111 H)+(24)*z^2*T (D00000002 H) +
  (112)*z^1*T (D00000012 H)+(168)*z^0*T (D00000112 H)):=by
  rw[naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Ll 8
theorem nbk8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 have eq:(1680:Form k)*(z^6*T (D00001122 H)) =
  ((72)*z^1)*(D00000003 (T H))+((17)*z^4)*(D00000000 (T H)) +
  ((-168)*z^0)*(D00000013 (T H))+((-176)*z^3)*(D00000001 (T H)) +
  ((420)*z^2)*(D00000011 (T H))+((-280)*z^1)*(D00000111 (T H)) +
  ((70)*z^0)*(D00001111 (T H))+z^8*((45)*z^4*T (D00000000 H)+(200)*z^3*T (D00000001 H) +
  (308)*z^2*T (D00000011 H)+(168)*z^1*T (D00000111 H) +
  (-128)*z^2*T (D00000002 H)+(-560)*z^1*T (D00000012 H) +
  (-672)*z^0*T (D00000112 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht,na0K α β hi ht,na5L α β hi ht,nbi4 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00000111 h₀) <+|> Rr (P00001111 h₀) <+|> Ll 8
theorem force8_00000222(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=224) Dp Dp)
 have eq:(224:Form k)*(z^6*T (D00000222 H)) =
  ((-16)*z^1)*(D00000003 (T H))+((-8)*z^4)*(D00000000 (T H)) +
  ((28)*z^0)*(D00000013 (T H))+((64)*z^3)*(D00000001 (T H)) +
  ((-140)*z^2)*(D00000011 (T H))+((112)*z^1)*(D00000111 (T H)) +
  ((-35)*z^0)*(D00001111 (T H))+z^8*((-5)*z^4*T (D00000000 H)+(-20)*z^3*T (D00000001 H) +
  (-14)*z^2*T (D00000011 H)+(28)*z^1*T (D00000111 H) +
  (35)*z^0*T (D00001111 H)+(16)*z^2*T (D00000002 H) +
  (112)*z^1*T (D00000012 H)+(168)*z^0*T (D00000112 H) +
  (56)*z^0*T (D00000022 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht,na0K α β hi ht,na5L α β hi ht,nbi4 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00000111 h₀) <+|> Rr (P00001111 h₀) <+|> Ll 8
theorem nbk7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 have eq:(1680:Form k)*(z^6*T (D00001113 H)) =
  ((-24)*z^1)*(D00000003 (T H))+((-3)*z^4)*(D00000000 (T H)) +
  ((40)*z^2)*(D00000002 (T H))+((-28)*z^0)*(D00000022 (T H))+z^8*((15)*z^4*T (D00000000 H) +
  (80)*z^3*T (D00000001 H)+(168)*z^2*T (D00000011 H) +
  (168)*z^1*T (D00000111 H)+(70)*z^0*T (D00001111 H) +
  (96)*z^1*T (D00000003 H)+(336)*z^0*T (D00000013 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,na12 α β hi ht,nb3a α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000002 h₀) <+|> Rr (P00000022 h₀) <+|> Ll 8
theorem nbk6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (D00000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=2016) Dp Dp)
 have eq:(2016:Form k)*(z^6*T (D00000123 H)) =
  ((-24)*z^1)*(D00000003 (T H))+((4)*z^4)*(D00000000 (T H)) +
  ((56)*z^0)*(D00000013 (T H))+((40)*z^2)*(D00000002 (T H)) +
  ((-40)*z^3)*(D00000001 (T H))+((28)*z^0)*(D00000022 (T H)) +
  ((140)*z^2)*(D00000011 (T H))+((-140)*z^1)*(D00000111 (T H)) +
  ((35)*z^0)*(D00001111 (T H))+((-168)*z^1)*(D00000012 (T H)) +
  ((84)*z^0)*(D00000112 (T H))+z^8*((-15)*z^4*T (D00000000 H)+(-60)*z^3*T (D00000001 H) +
  (-98)*z^2*T (D00000011 H)+(-84)*z^1*T (D00000111 H) +
  (-35)*z^0*T (D00001111 H)+(32)*z^2*T (D00000002 H) +
  (56)*z^1*T (D00000012 H)+(-72)*z^1*T (D00000003 H) +
  (-168)*z^0*T (D00000013 H)+(-56)*z^0*T (D00000022 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,naN7 α β hi ht,na12 α β hi ht,na0a α β hi ht,nb3a α β hi ht,na0K α β hi ht,na5L α β hi ht,nbi4 α β hi ht,nbi2 α β hi ht,ndn1 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000002 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000022 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00000111 h₀) <+|> Rr (P00001111 h₀) <+|> Rr (P00000012 h₀) <+|> Rr (P00000112 h₀) <+|> Ll 8
theorem nb4c(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=28) Dp Dp)
 have eq:(28:Form k)*(z^7*T (D000111111 H)) =
  ((1)*z^1)*(D000000003 (T H))+z^8*((-1)*z^5*T (D000000000 H)+(-8)*z^4*T (D000000001 H) +
  (-28)*z^3*T (D000000011 H)+(-56)*z^2*T (D000000111 H) +
  (-70)*z^1*T (D000001111 H)+(-56)*z^0*T (D000011111 H)):=by
  rw[naA6 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Ll 8
theorem nb39(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^7*T (D000011112 H)) =
  ((1)*z^1)*(D000000003 (T H))+((-4)*z^0)*(D000000013 (T H))+z^8*((3)*z^5*T (D000000000 H) +
  (20)*z^4*T (D000000001 H)+(56)*z^3*T (D000000011 H) +
  (84)*z^2*T (D000000111 H)+(70)*z^1*T (D000001111 H) +
  (28)*z^0*T (D000011111 H)+(-8)*z^3*T (D000000002 H) +
  (-56)*z^2*T (D000000012 H)+(-168)*z^1*T (D000000112 H) +
  (-280)*z^0*T (D000001112 H)):=by
  rw[naA6 α β hi ht,na0b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000013 h₀) <+|> Ll 8
theorem nb37(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^7*T (D000001122 H)) =
  ((1)*z^1)*(D000000003 (T H))+((-8)*z^0)*(D000000013 (T H)) +
  ((4)*z^2)*(D000000011 (T H))+z^8*((3)*z^5*T (D000000000 H)+(20)*z^4*T (D000000001 H) +
  (56)*z^3*T (D000000011 H)+(84)*z^2*T (D000000111 H) +
  (70)*z^1*T (D000001111 H)+(28)*z^0*T (D000011111 H) +
  (-16)*z^1*T (D000000022 H)+(-112)*z^0*T (D000000122 H)):=by
  rw[naA6 α β hi ht,na0b α β hi ht,na0J α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000011 h₀) <+|> Ll 8
theorem nb34(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=224) Dp Dp)
 have eq:(224:Form k)*(z^7*T (D000000222 H)) =
  ((7)*z^1)*(D000000003 (T H))+((-84)*z^0)*(D000000013 (T H)) +
  ((60)*z^2)*(D000000011 (T H))+((-28)*z^1)*(D000000111 (T H))+z^8*((45)*z^5*T (D000000000 H) +
  (280)*z^4*T (D000000001 H)+(728)*z^3*T (D000000011 H) +
  (1008)*z^2*T (D000000111 H)+(770)*z^1*T (D000001111 H) +
  (280)*z^0*T (D000011111 H)+(-96)*z^3*T (D000000002 H) +
  (-504)*z^2*T (D000000012 H)+(-1008)*z^1*T (D000000112 H) +
  (-840)*z^0*T (D000001112 H)+(96)*z^1*T (D000000022 H) +
  (336)*z^0*T (D000000122 H)):=by
  rw[naA6 α β hi ht,na0b α β hi ht,na0J α β hi ht,na2T α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Ll 8
theorem nb36(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^7*T (D000001113 H)) =
  ((-1)*z^1)*(D000000003 (T H))+((1)*z^2)*(D000000002 (T H))+z^8*((-6)*z^2*T (D000000003 H) +
  (-48)*z^1*T (D000000013 H)+(-168)*z^0*T (D000000113 H)):=by
  rw[naA6 α β hi ht,na11 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000002 h₀) <+|> Ll 8
theorem nb33(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=672) Dp Dp)
 have eq:(672:Form k)*(z^7*T (D000000123 H)) =
  ((-5)*z^1)*(D000000003 (T H))+((8)*z^0)*(D000000013 (T H)) +
  ((5)*z^2)*(D000000002 (T H))+((-8)*z^1)*(D000000012 (T H))+z^8*((18)*z^2*T (D000000003 H) +
  (96)*z^1*T (D000000013 H)+(168)*z^0*T (D000000113 H) +
  (-96)*z^0*T (D000000023 H)):=by
  rw[naA6 α β hi ht,na0b α β hi ht,na11 α β hi ht,nbi1 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000012 h₀) <+|> Ll 8
theorem nb38(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=84) Dp Dp)
 have eq:(84:Form k)*(z^7*T (D0000111111 H)) =
  ((1)*z^0)*(D0000000003 (T H))+z^8*((-1)*z^5*T (D0000000000 H)+(-9)*z^4*T (D0000000001 H) +
  (-36)*z^3*T (D0000000011 H)+(-84)*z^2*T (D0000000111 H) +
  (-126)*z^1*T (D0000001111 H)+(-126)*z^0*T (D0000011111 H)):=by
  rw[naN6 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Ll 8
theorem nb35(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=252) Dp Dp)
 have eq:(252:Form k)*(z^7*T (D0000011112 H)) =
  ((1)*z^0)*(D0000000003 (T H))+((-1)*z^2)*(D0000000001 (T H))+z^8*((-2)*z^3*T (D0000000002 H) +
  (-18)*z^2*T (D0000000012 H)+(-72)*z^1*T (D0000000112 H) +
  (-168)*z^0*T (D0000001112 H)):=by
  rw[naN6 α β hi ht,na5I α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Ll 8
theorem nbk5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^7*T (D0000001122 H)) =
  ((7)*z^0)*(D0000000003 (T H))+((-10)*z^2)*(D0000000001 (T H)) +
  ((9)*z^1)*(D0000000011 (T H))+z^8*((-6)*z^5*T (D0000000000 H)+(-45)*z^4*T (D0000000001 H) +
  (-144)*z^3*T (D0000000011 H)+(-252)*z^2*T (D0000000111 H) +
  (-252)*z^1*T (D0000001111 H)+(-126)*z^0*T (D0000011111 H) +
  (16)*z^3*T (D0000000002 H)+(108)*z^2*T (D0000000012 H) +
  (288)*z^1*T (D0000000112 H)+(336)*z^0*T (D0000001112 H) +
  (-36)*z^1*T (D0000000022 H)+(-288)*z^0*T (D0000000122 H)):=by
  rw[naN6 α β hi ht,na5I α β hi ht,na5K α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Ll 8
theorem nbk3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=96) Dp Dp)
 have eq:(96:Form k)*(z^7*T (D0000000222 H)) =
  ((12)*z^0)*(D0000000003 (T H))+((-20)*z^2)*(D0000000001 (T H)) +
  ((27)*z^1)*(D0000000011 (T H))+((-12)*z^0)*(D0000000111 (T H))+z^8*((-7)*z^5*T (D0000000000 H) +
  (-60)*z^4*T (D0000000001 H)+(-216)*z^3*T (D0000000011 H) +
  (-420)*z^2*T (D0000000111 H)+(-462)*z^1*T (D0000001111 H) +
  (-252)*z^0*T (D0000011111 H)+(-4)*z^3*T (D0000000002 H) +
  (72)*z^1*T (D0000000112 H)+(168)*z^0*T (D0000001112 H) +
  (36)*z^1*T (D0000000022 H)+(144)*z^0*T (D0000000122 H)):=by
  rw[naN6 α β hi ht,na5I α β hi ht,na5K α β hi ht,nb29 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Ll 8
theorem nbk4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have eq:(504:Form k)*(z^7*T (D0000001113 H)) =
  ((-1)*z^0)*(D0000000003 (T H))+((1)*z^1)*(D0000000002 (T H))+z^8*((-6)*z^2*T (D0000000003 H) +
  (-54)*z^1*T (D0000000013 H)+(-216)*z^0*T (D0000000113 H)):=by
  rw[naN6 α β hi ht,na5J α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000002 h₀) <+|> Ll 8
theorem nbk2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 8-7)∣T (D0000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=864) Dp Dp)
 have eq:(864:Form k)*(z^7*T (D0000000123 H)) =
  ((-8)*z^0)*(D0000000003 (T H))+((6)*z^1)*(D0000000002 (T H)) +
  ((5)*z^2)*(D0000000001 (T H))+((-9)*z^0)*(D0000000012 (T H))+z^8*((6)*z^5*T (D0000000000 H) +
  (45)*z^4*T (D0000000001 H)+(144)*z^3*T (D0000000011 H) +
  (252)*z^2*T (D0000000111 H)+(252)*z^1*T (D0000001111 H) +
  (126)*z^0*T (D0000011111 H)+(18)*z^2*T (D0000000003 H) +
  (108)*z^1*T (D0000000013 H)+(216)*z^0*T (D0000000113 H) +
  (-8)*z^3*T (D0000000002 H)+(-54)*z^2*T (D0000000012 H) +
  (-144)*z^1*T (D0000000112 H)+(-168)*z^0*T (D0000001112 H) +
  (-108)*z^0*T (D0000000023 H)):=by
  rw[naN6 α β hi ht,na5J α β hi ht,na5I α β hi ht,nb28 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000002 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000012 h₀) <+|> Ll 8
theorem nb45(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=8) Dp Dp)
 have eq:(8:Form k)*(z^4*T (D222 H)) =
  ((-3)*z^0)*(D133 (T H))+((3)*z^2)*(D113 (T H)) +
  ((-1)*z^4)*(D111 (T H))+z^9*((1)*z^1*T (D000 H)):=by
  rw[ex133 α β hi ht,ex113 α β hi ht,ex111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P133 h₀) <+|> Rr (P113 h₀) <+|> Rr (P111 h₀) <+|> Ll 9
theorem nb44(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-4)∣T (D123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=4)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^4*T (D123 H)) =
  ((-2)*z^0)*(D133 (T H))+((-1)*z^0)*(D223 (T H)) +
  ((2)*z^1)*(D123 (T H))+((2)*z^2)*(D023 (T H)) +
  ((2)*z^3)*(D013 (T H))+((-2)*z^4)*(D012 (T H))+z^9*((-1)*z^1*T (D000 H) +
  (-2)*z^0*T (D001 H)):=by
  rw[ex133 α β hi ht,ex223 α β hi ht,ex123 α β hi ht,ex023 α β hi ht,ex013 α β hi ht,ex012 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P133 h₀) <+|> Rr (P223 h₀) <+|> Rr (P123 h₀) <+|> Rr (P023 h₀) <+|> Rr (P013 h₀) <+|> Rr (P012 h₀) <+|> Ll 9
theorem nb43(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^5*T (D1122 H)) =
  ((24)*z^0)*(D0133 (T H))+((4)*z^1)*(D1113 (T H)) +
  ((-1)*z^3)*(D1111 (T H))+((-12)*z^2)*(D0113 (T H)) +
  ((-12)*z^3)*(D0013 (T H))+((6)*z^5)*(D0011 (T H))+z^9*((-9)*z^2*T (D0000 H) +
  (16)*z^0*T (D0002 H)+(6)*z^0*T (D0011 H)):=by
  rw[ex0133 α β hi ht,ex1113 α β hi ht,ex1111 α β hi ht,ex0113 α β hi ht,ex0013 α β hi ht,ex0011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0133 h₀) <+|> Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P0113 h₀) <+|> Rr (P0013 h₀) <+|> Rr (P0011 h₀) <+|> Ll 9
theorem nb4Z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=16) Dp Dp)
 have eq:(16:Form k)*(z^5*T (D0222 H)) =
  ((2)*z^1)*(D1113 (T H))+((-1)*z^3)*(D1111 (T H))+z^9*((-1)*z^2*T (D0000 H) +
  (4)*z^0*T (D0002 H)):=by
  rw[ex1113 α β hi ht,ex1111 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Ll 9
theorem nb42(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D1113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=36) Dp Dp)
 have eq:(36:Form k)*(z^5*T (D1113 H)) =
  ((-4)*z^1)*(D1113 (T H))+((-6)*z^4)*(D0003 (T H)) +
  ((1)*z^3)*(D1111 (T H))+((6)*z^0)*(D1123 (T H)) +
  ((9)*z^0)*(D0223 (T H))+((-18)*z^2)*(D0023 (T H)) +
  ((-4)*z^0)*(D1222 (T H))+((6)*z^5)*(D0002 (T H))+z^9*((10)*z^2*T (D0000 H) +
  (27)*z^1*T (D0001 H)+(18)*z^0*T (D0011 H)):=by
  rw[ex1113 α β hi ht,ex0003 α β hi ht,ex1111 α β hi ht,ex1123 α β hi ht,ex0223 α β hi ht,ex0023 α β hi ht,ex1222 α β hi ht,ex0002 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P1113 h₀) <+|> Rr (P0003 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P1123 h₀) <+|> Rr (P0223 h₀) <+|> Rr (P0023 h₀) <+|> Rr (P1222 h₀) <+|> Rr (P0002 h₀) <+|> Ll 9
theorem nb4Y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D0123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=72) Dp Dp)
 have eq:(72:Form k)*(z^5*T (D0123 H)) =
  ((6)*z^0)*(D0133 (T H))+((-4)*z^1)*(D1113 (T H)) +
  ((1)*z^3)*(D1111 (T H))+((6)*z^0)*(D1123 (T H)) +
  ((3)*z^0)*(D0223 (T H))+((-2)*z^0)*(D1222 (T H)) +
  ((-6)*z^1)*(D0123 (T H))+z^9*((-4)*z^2*T (D0000 H)+(-3)*z^1*T (D0001 H) +
  (4)*z^0*T (D0002 H)):=by
  rw[ex0133 α β hi ht,ex1113 α β hi ht,ex1111 α β hi ht,ex1123 α β hi ht,ex0223 α β hi ht,ex1222 α β hi ht,ex0123 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0133 h₀) <+|> Rr (P1113 h₀) <+|> Rr (P1111 h₀) <+|> Rr (P1123 h₀) <+|> Rr (P0223 h₀) <+|> Rr (P1222 h₀) <+|> Rr (P0123 h₀) <+|> Ll 9
theorem nb41(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D11112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^5*T (D11112 H)) =
  ((-10)*z^0)*(D00033 (T H))+((5)*z^3)*(D00003 (T H)) +
  ((-1)*z^1)*(D11111 (T H))+((5)*z^2)*(D01111 (T H)) +
  ((-5)*z^5)*(D00001 (T H))+((-10)*z^3)*(D00111 (T H)) +
  ((10)*z^4)*(D00011 (T H))+z^9*((6)*z^2*T (D00000 H)+(15)*z^1*T (D00001 H) +
  (10)*z^0*T (D00011 H)):=by
  rw[ex00033 α β hi ht,ex00003 α β hi ht,ex11111 α β hi ht,ex01111 α β hi ht,ex00001 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00033 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00001 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 9
theorem nb4X(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^5*T (D01122 H)) =
  ((6)*z^0)*(D00033 (T H))+((-4)*z^0)*(D01113 (T H)) +
  ((-12)*z^2)*(D00013 (T H))+((12)*z^1)*(D00113 (T H)) +
  ((3)*z^2)*(D01111 (T H))+((-8)*z^3)*(D00111 (T H)) +
  ((6)*z^4)*(D00011 (T H))+z^9*((-3)*z^2*T (D00000 H)+(-7)*z^1*T (D00001 H) +
  (-4)*z^0*T (D00011 H)):=by
  rw[ex00033 α β hi ht,ex01113 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00033 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 9
theorem nb4T(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^5*T (D00222 H)) =
  ((-10)*z^0)*(D00033 (T H))+((1)*z^1)*(D11111 (T H)) +
  ((20)*z^0)*(D01113 (T H))+((20)*z^2)*(D00013 (T H)) +
  ((-30)*z^1)*(D00113 (T H))+((-15)*z^2)*(D01111 (T H)) +
  ((20)*z^3)*(D00111 (T H))+((-10)*z^4)*(D00011 (T H))+z^9*((4)*z^2*T (D00000 H) +
  (15)*z^1*T (D00001 H)+(10)*z^0*T (D00011 H) +
  (10)*z^0*T (D00002 H)):=by
  rw[ex00033 α β hi ht,ex11111 α β hi ht,ex01113 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex01111 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00033 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Ll 9
theorem nb4W(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D01113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^5*T (D01113 H)) =
  ((-2)*z^0)*(D00033 (T H))+((-1)*z^3)*(D00003 (T H)) +
  ((2)*z^1)*(D11111 (T H))+((-4)*z^0)*(D01113 (T H)) +
  ((4)*z^2)*(D00013 (T H))+((6)*z^1)*(D00113 (T H)) +
  ((-3)*z^0)*(D11112 (T H))+((-3)*z^2)*(D01111 (T H)) +
  ((1)*z^4)*(D00002 (T H))+((2)*z^0)*(D00222 (T H)) +
  ((-12)*z^0)*(D00123 (T H))+((-2)*z^4)*(D00011 (T H)) +
  ((8)*z^1)*(D01112 (T H))+z^9*((4)*z^2*T (D00000 H)+(7)*z^1*T (D00001 H) +
  (4)*z^0*T (D00011 H)+(-4)*z^0*T (D00002 H)):=by
  rw[ex00033 α β hi ht,ex00003 α β hi ht,ex11111 α β hi ht,ex01113 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex11112 α β hi ht,ex01111 α β hi ht,ex00002 α β hi ht,ex00222 α β hi ht,ex00123 α β hi ht,ex00011 α β hi ht,ex01112 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00033 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P11112 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P01112 h₀) <+|> Ll 9
theorem nb4S(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-5)∣T (D00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=5)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have eq:(720:Form k)*(z^5*T (D00123 H)) =
  ((-50)*z^0)*(D00033 (T H))+((15)*z^3)*(D00003 (T H)) +
  ((8)*z^1)*(D11111 (T H))+((-80)*z^0)*(D01113 (T H)) +
  ((60)*z^1)*(D00023 (T H))+((-20)*z^2)*(D00013 (T H)) +
  ((150)*z^1)*(D00113 (T H))+((-15)*z^0)*(D11112 (T H)) +
  ((15)*z^2)*(D01111 (T H))+((-15)*z^4)*(D00002 (T H)) +
  ((10)*z^0)*(D00222 (T H))+((-120)*z^0)*(D00123 (T H)) +
  ((-60)*z^3)*(D00111 (T H))+((10)*z^4)*(D00011 (T H)) +
  ((60)*z^1)*(D01112 (T H))+z^9*((32)*z^2*T (D00000 H)+(45)*z^1*T (D00001 H) +
  (20)*z^0*T (D00011 H)+(-40)*z^0*T (D00002 H)):=by
  rw[ex00033 α β hi ht,ex00003 α β hi ht,ex11111 α β hi ht,ex01113 α β hi ht,ex00023 α β hi ht,ex00013 α β hi ht,ex00113 α β hi ht,ex11112 α β hi ht,ex01111 α β hi ht,ex00002 α β hi ht,ex00222 α β hi ht,ex00123 α β hi ht,ex00111 α β hi ht,ex00011 α β hi ht,ex01112 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00033 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P11112 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P01112 h₀) <+|> Ll 9
theorem nb40(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=1) Dp Dp)
 have eq:(1:Form k)*(z^6*T (D111111 H)) =
  ((15)*z^0)*(D000033 (T H))+((-6)*z^3)*(D000003 (T H)) +
  ((1)*z^6)*(D000000 (T H))+z^9*((-10)*z^3*T (D000000 H)+(-36)*z^2*T (D000001 H) +
  (-45)*z^1*T (D000011 H)+(-20)*z^0*T (D000111 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,nbh8 α β hi ht]
  ring1
 rw[Nat.cast_one,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P000000 h₀) <+|> Ll 9
theorem nb4V(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=10) Dp Dp)
 have eq:(10:Form k)*(z^6*T (D011112 H)) =
  ((25)*z^0)*(D000033 (T H))+((-4)*z^3)*(D000003 (T H)) +
  ((-2)*z^0)*(D111111 (T H))+((-25)*z^2)*(D000013 (T H)) +
  ((-10)*z^0)*(D001113 (T H))+((9)*z^1)*(D011111 (T H)) +
  ((30)*z^1)*(D000113 (T H))+((4)*z^5)*(D000001 (T H)) +
  ((-10)*z^2)*(D001111 (T H))+z^9*((-17)*z^3*T (D000000 H)+(-59)*z^2*T (D000001 H) +
  (-70)*z^1*T (D000011 H)+(-30)*z^0*T (D000111 H) +
  (4)*z^1*T (D000002 H)+(10)*z^0*T (D000012 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,nbi8 α β hi ht,naN8 α β hi ht,nb3f α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P111111 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P001113 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Ll 9
theorem nb4R(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^6*T (D001122 H)) =
  ((60)*z^0)*(D000033 (T H))+((-12)*z^3)*(D000003 (T H)) +
  ((-2)*z^0)*(D111111 (T H))+((-60)*z^2)*(D000013 (T H)) +
  ((-20)*z^0)*(D001113 (T H))+((12)*z^1)*(D011111 (T H)) +
  ((60)*z^1)*(D000113 (T H))+((12)*z^5)*(D000001 (T H)) +
  ((-15)*z^2)*(D001111 (T H))+z^9*((-35)*z^3*T (D000000 H)+(-122)*z^2*T (D000001 H) +
  (-145)*z^1*T (D000011 H)+(-60)*z^0*T (D000111 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,nbi8 α β hi ht,naN8 α β hi ht,nb3f α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P111111 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P001113 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Ll 9
theorem nb4N(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=80) Dp Dp)
 have eq:(80:Form k)*(z^6*T (D000222 H)) =
  ((30)*z^0)*(D000033 (T H))+((-6)*z^3)*(D000003 (T H)) +
  ((-2)*z^0)*(D111111 (T H))+((-30)*z^2)*(D000013 (T H)) +
  ((9)*z^1)*(D011111 (T H))+((30)*z^1)*(D000113 (T H)) +
  ((6)*z^5)*(D000001 (T H))+((-15)*z^2)*(D001111 (T H))+z^9*((-22)*z^3*T (D000000 H) +
  (-69)*z^2*T (D000001 H)+(-75)*z^1*T (D000011 H) +
  (-30)*z^0*T (D000111 H)+(18)*z^1*T (D000002 H) +
  (30)*z^0*T (D000012 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,nbi8 α β hi ht,naN8 α β hi ht,naO0 α β hi ht,naU6 α β hi ht,naL5 α β hi ht,naN9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P111111 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Ll 9
theorem nb4Q(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=180) Dp Dp)
 have eq:(180:Form k)*(z^6*T (D001113 H)) =
  ((45)*z^0)*(D000033 (T H))+((-18)*z^3)*(D000003 (T H)) +
  ((-45)*z^1)*(D000023 (T H))+((18)*z^4)*(D000002 (T H)) +
  ((10)*z^0)*(D000222 (T H))+z^9*((-10)*z^3*T (D000000 H)+(-30)*z^2*T (D000001 H) +
  (-30)*z^1*T (D000011 H)+(-10)*z^0*T (D000111 H) +
  (-18)*z^0*T (D000003 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,naX4 α β hi ht,na13 α β hi ht,ndn3 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000002 h₀) <+|> Rr (P000222 h₀) <+|> Ll 9
theorem nb4M(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=1440) Dp Dp)
 have eq:(1440:Form k)*(z^6*T (D000123 H)) =
  ((-330)*z^0)*(D000033 (T H))+((69)*z^3)*(D000003 (T H)) +
  ((18)*z^0)*(D111111 (T H))+((30)*z^1)*(D000023 (T H)) +
  ((300)*z^2)*(D000013 (T H))+((60)*z^0)*(D001113 (T H)) +
  ((-90)*z^1)*(D011111 (T H))+((-270)*z^1)*(D000113 (T H)) +
  ((-9)*z^4)*(D000002 (T H))+((-60)*z^5)*(D000001 (T H)) +
  ((105)*z^2)*(D001111 (T H))+((10)*z^0)*(D000222 (T H)) +
  ((-60)*z^0)*(D000123 (T H))+((15)*z^0)*(D011112 (T H))+z^9*((212)*z^3*T (D000000 H) +
  (705)*z^2*T (D000001 H)+(795)*z^1*T (D000011 H) +
  (320)*z^0*T (D000111 H)+(-84)*z^1*T (D000002 H) +
  (-36)*z^0*T (D000003 H)+(-180)*z^0*T (D000012 H)):=by
  rw[na2Y α β hi ht,naA8 α β hi ht,nbi8 α β hi ht,naX4 α β hi ht,naN8 α β hi ht,nb3f α β hi ht,naO0 α β hi ht,naU6 α β hi ht,na13 α β hi ht,naL5 α β hi ht,naN9 α β hi ht,ndn3 α β hi ht,nm7W α β hi ht,nm7Y α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000033 h₀) <+|> Rr (P000003 h₀) <+|> Rr (P111111 h₀) <+|> Rr (P000023 h₀) <+|> Rr (P000013 h₀) <+|> Rr (P001113 h₀) <+|> Rr (P011111 h₀) <+|> Rr (P000113 h₀) <+|> Rr (P000002 h₀) <+|> Rr (P000001 h₀) <+|> Rr (P001111 h₀) <+|> Rr (P000222 h₀) <+|> Rr (P000123 h₀) <+|> Rr (P011112 h₀) <+|> Ll 9
theorem nb4U(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=7) Dp Dp)
 have eq:(7:Form k)*(z^6*T (D0111111 H)) =
  ((-14)*z^2)*(D0000003 (T H))+((3)*z^5)*(D0000000 (T H)) +
  ((42)*z^0)*(D0000023 (T H))+((-21)*z^1)*(D0000022 (T H))+z^9*((-10)*z^3*T (D0000000 H) +
  (-42)*z^2*T (D0000001 H)+(-63)*z^1*T (D0000011 H) +
  (-35)*z^0*T (D0000111 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,na0L α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000022 h₀) <+|> Ll 9
theorem nb4P(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=70) Dp Dp)
 have eq:(70:Form k)*(z^6*T (D0011112 H)) =
  ((21)*z^2)*(D0000003 (T H))+((2)*z^5)*(D0000000 (T H)) +
  ((-56)*z^0)*(D0000023 (T H))+((-35)*z^4)*(D0000001 (T H)) +
  ((-7)*z^0)*(D0011111 (T H))+((28)*z^1)*(D0000022 (T H)) +
  ((70)*z^3)*(D0000011 (T H))+((35)*z^1)*(D0001111 (T H)) +
  ((-70)*z^2)*(D0000111 (T H))+z^9*((12)*z^3*T (D0000000 H)+(49)*z^2*T (D0000001 H) +
  (70)*z^1*T (D0000011 H)+(35)*z^0*T (D0000111 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,naL4 α β hi ht,na14 α β hi ht,na0L α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000022 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Ll 9
theorem nb4L(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (D0001122 H)) =
  ((-42)*z^2)*(D0000003 (T H))+((-8)*z^5)*(D0000000 (T H)) +
  ((168)*z^0)*(D0000023 (T H))+((-42)*z^1)*(D0000013 (T H)) +
  ((98)*z^4)*(D0000001 (T H))+((42)*z^0)*(D0011111 (T H)) +
  ((-84)*z^1)*(D0000022 (T H))+((-210)*z^3)*(D0000011 (T H)) +
  ((-175)*z^1)*(D0001111 (T H))+((280)*z^2)*(D0000111 (T H))+z^9*((-27)*z^3*T (D0000000 H) +
  (-119)*z^2*T (D0000001 H)+(-189)*z^1*T (D0000011 H) +
  (-105)*z^0*T (D0000111 H)+(-28)*z^1*T (D0000002 H) +
  (-84)*z^0*T (D0000012 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,na14 α β hi ht,na0L α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000022 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Ll 9
theorem nbm1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^6*T (D0000222 H)) =
  ((35)*z^2)*(D0000003 (T H))+((4)*z^5)*(D0000000 (T H)) +
  ((-126)*z^1)*(D0000013 (T H))+((-63)*z^4)*(D0000001 (T H)) +
  ((105)*z^0)*(D0000113 (T H))+((-21)*z^0)*(D0011111 (T H)) +
  ((210)*z^3)*(D0000011 (T H))+((105)*z^1)*(D0001111 (T H)) +
  ((-245)*z^2)*(D0000111 (T H))+z^9*((-4)*z^3*T (D0000000 H)+(7)*z^2*T (D0000001 H) +
  (42)*z^1*T (D0000011 H)+(35)*z^0*T (D0000111 H) +
  (42)*z^1*T (D0000002 H)+(84)*z^0*T (D0000012 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,na2W α β hi ht,na14 α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000113 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Ll 9
theorem nb4K(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (D0001113 H)) =
  ((-28)*z^2)*(D0000003 (T H))+((3)*z^5)*(D0000000 (T H)) +
  ((126)*z^0)*(D0000023 (T H))+((-126)*z^1)*(D0000013 (T H)) +
  ((70)*z^3)*(D0000002 (T H))+((-63)*z^4)*(D0000001 (T H)) +
  ((105)*z^0)*(D0000113 (T H))+((-21)*z^0)*(D0011111 (T H)) +
  ((-147)*z^1)*(D0000022 (T H))+((210)*z^3)*(D0000011 (T H)) +
  ((105)*z^1)*(D0001111 (T H))+((-210)*z^2)*(D0000111 (T H)) +
  ((105)*z^0)*(D0000122 (T H))+((-105)*z^1)*(D0000112 (T H))+z^9*((-24)*z^3*T (D0000000 H) +
  (-63)*z^2*T (D0000001 H)+(-42)*z^1*T (D0000011 H) +
  (-42)*z^0*T (D0000003 H)+(42)*z^1*T (D0000002 H) +
  (84)*z^0*T (D0000012 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,naQ2 α β hi ht,na2U α β hi ht,naL4 α β hi ht,na2W α β hi ht,na14 α β hi ht,na0L α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht,nbi7 α β hi ht,nbi5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000002 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000113 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000022 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Rr (P0000122 h₀) <+|> Rr (P0000112 h₀) <+|> Ll 9
theorem nbm0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-6)∣T (D0000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=6)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^6*T (D0000123 H)) =
  ((-14)*z^2)*(D0000003 (T H))+((-1)*z^5)*(D0000000 (T H)) +
  ((-56)*z^0)*(D0000023 (T H))+((112)*z^1)*(D0000013 (T H)) +
  ((21)*z^4)*(D0000001 (T H))+((-70)*z^0)*(D0000113 (T H)) +
  ((7)*z^0)*(D0011111 (T H))+((63)*z^1)*(D0000022 (T H)) +
  ((-70)*z^3)*(D0000011 (T H))+((-35)*z^1)*(D0001111 (T H)) +
  ((70)*z^2)*(D0000111 (T H))+((-70)*z^2)*(D0000012 (T H)) +
  ((-35)*z^0)*(D0000122 (T H))+((70)*z^1)*(D0000112 (T H))+z^9*((8)*z^3*T (D0000000 H) +
  (21)*z^2*T (D0000001 H)+(14)*z^1*T (D0000011 H) +
  (-14)*z^1*T (D0000002 H)+(-28)*z^0*T (D0000012 H)):=by
  rw[naA7 α β hi ht,naA5 α β hi ht,na0M α β hi ht,naQ2 α β hi ht,naL4 α β hi ht,na2W α β hi ht,na14 α β hi ht,na0L α β hi ht,naU5 α β hi ht,na0d α β hi ht,na0c α β hi ht,nbi3 α β hi ht,nbi7 α β hi ht,nbi5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000003 h₀) <+|> Rr (P0000000 h₀) <+|> Rr (P0000023 h₀) <+|> Rr (P0000013 h₀) <+|> Rr (P0000001 h₀) <+|> Rr (P0000113 h₀) <+|> Rr (P0011111 h₀) <+|> Rr (P0000022 h₀) <+|> Rr (P0000011 h₀) <+|> Rr (P0001111 h₀) <+|> Rr (P0000111 h₀) <+|> Rr (P0000012 h₀) <+|> Rr (P0000122 h₀) <+|> Rr (P0000112 h₀) <+|> Ll 9
theorem nb4O(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=28) Dp Dp)
 have eq:(28:Form k)*(z^7*T (D00111111 H)) =
  ((-8)*z^2)*(D00000003 (T H))+((3)*z^5)*(D00000000 (T H))+z^9*((5)*z^4*T (D00000000 H) +
  (32)*z^3*T (D00000001 H)+(84)*z^2*T (D00000011 H) +
  (112)*z^1*T (D00000111 H)+(70)*z^0*T (D00001111 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Ll 9
theorem nb4J(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=280) Dp Dp)
 have eq:(280:Form k)*(z^7*T (D00011112 H)) =
  ((3)*z^5)*(D00000000 (T H))+((28)*z^1)*(D00000013 (T H)) +
  ((-16)*z^4)*(D00000001 (T H))+z^9*((-15)*z^4*T (D00000000 H)+(-80)*z^3*T (D00000001 H) +
  (-168)*z^2*T (D00000011 H)+(-168)*z^1*T (D00000111 H) +
  (-70)*z^0*T (D00001111 H)+(24)*z^2*T (D00000002 H) +
  (112)*z^1*T (D00000012 H)+(168)*z^0*T (D00000112 H)):=by
  rw[naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Ll 9
theorem nb4H(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1680) Dp Dp)
 have eq:(1680:Form k)*(z^7*T (D00001122 H)) =
  ((8)*z^2)*(D00000003 (T H))+((15)*z^5)*(D00000000 (T H)) +
  ((56)*z^1)*(D00000013 (T H))+((-96)*z^4)*(D00000001 (T H)) +
  ((-168)*z^0)*(D00000113 (T H))+((140)*z^3)*(D00000011 (T H))+z^9*((45)*z^4*T (D00000000 H) +
  (160)*z^3*T (D00000001 H)+(168)*z^2*T (D00000011 H) +
  (-70)*z^0*T (D00001111 H)+(-192)*z^2*T (D00000002 H) +
  (-672)*z^1*T (D00000012 H)+(-672)*z^0*T (D00000112 H) +
  (112)*z^0*T (D00000022 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht,ndn2 α β hi ht,na0K α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000113 h₀) <+|> Rr (P00000011 h₀) <+|> Ll 9
theorem nb4D(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2240) Dp Dp)
 have eq:(2240:Form k)*(z^7*T (D00000222 H)) =
  ((52)*z^2)*(D00000003 (T H))+((-57)*z^5)*(D00000000 (T H)) +
  ((-420)*z^1)*(D00000013 (T H))+((276)*z^4)*(D00000001 (T H)) +
  ((504)*z^0)*(D00000113 (T H))+((-280)*z^3)*(D00000011 (T H)) +
  ((-28)*z^0)*(D00011111 (T H))+z^9*((-47)*z^4*T (D00000000 H)+(-76)*z^3*T (D00000001 H) +
  (252)*z^2*T (D00000011 H)+(700)*z^1*T (D00000111 H) +
  (490)*z^0*T (D00001111 H)+(328)*z^2*T (D00000002 H) +
  (1344)*z^1*T (D00000012 H)+(1512)*z^0*T (D00000112 H) +
  (224)*z^0*T (D00000022 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,naN7 α β hi ht,na0a α β hi ht,ndn2 α β hi ht,na0K α β hi ht,nm7U α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000113 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00011111 h₀) <+|> Ll 9
theorem nb4G(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=840) Dp Dp)
 have eq:(840:Form k)*(z^7*T (D00001113 H)) =
  ((-4)*z^2)*(D00000003 (T H))+((-3)*z^5)*(D00000000 (T H)) +
  ((-28)*z^0)*(D00000023 (T H))+((20)*z^3)*(D00000002 (T H))+z^9*((15)*z^4*T (D00000000 H) +
  (80)*z^3*T (D00000001 H)+(168)*z^2*T (D00000011 H) +
  (168)*z^1*T (D00000111 H)+(70)*z^0*T (D00001111 H) +
  (48)*z^1*T (D00000003 H)+(168)*z^0*T (D00000013 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,ndn0 α β hi ht,na12 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000023 h₀) <+|> Rr (P00000002 h₀) <+|> Ll 9
theorem nb4C(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D00000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have eq:(504:Form k)*(z^7*T (D00000123 H)) =
  ((-9)*z^2)*(D00000003 (T H))+((-3)*z^5)*(D00000000 (T H)) +
  ((-14)*z^0)*(D00000023 (T H))+((21)*z^1)*(D00000013 (T H)) +
  ((20)*z^3)*(D00000002 (T H))+((6)*z^4)*(D00000001 (T H)) +
  ((-42)*z^2)*(D00000012 (T H))+((21)*z^0)*(D00000122 (T H))+z^9*((10)*z^3*T (D00000001 H) +
  (42)*z^2*T (D00000011 H)+(63)*z^1*T (D00000111 H) +
  (35)*z^0*T (D00001111 H)+(-36)*z^1*T (D00000003 H) +
  (-84)*z^0*T (D00000013 H)+(12)*z^2*T (D00000002 H) +
  (42)*z^1*T (D00000012 H)+(42)*z^0*T (D00000112 H)):=by
  rw[naH7 α β hi ht,naN5 α β hi ht,ndn0 α β hi ht,naN7 α β hi ht,na12 α β hi ht,na0a α β hi ht,nbi2 α β hi ht,nm7T α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000023 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000002 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000012 h₀) <+|> Rr (P00000122 h₀) <+|> Ll 9
theorem nb4I(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=84) Dp Dp)
 have eq:(84:Form k)*(z^7*T (D000111111 H)) =
  ((-9)*z^1)*(D000000003 (T H))+((4)*z^4)*(D000000000 (T H))+z^9*((5)*z^4*T (D000000000 H) +
  (36)*z^3*T (D000000001 H)+(108)*z^2*T (D000000011 H) +
  (168)*z^1*T (D000000111 H)+(126)*z^0*T (D000001111 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Ll 9
theorem nb4F(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=420) Dp Dp)
 have eq:(420:Form k)*(z^7*T (D000011112 H)) =
  ((-3)*z^1)*(D000000003 (T H))+((4)*z^4)*(D000000000 (T H)) +
  ((24)*z^0)*(D000000013 (T H))+((-15)*z^3)*(D000000001 (T H))+z^9*((-10)*z^4*T (D000000000 H) +
  (-60)*z^3*T (D000000001 H)+(-144)*z^2*T (D000000011 H) +
  (-168)*z^1*T (D000000111 H)+(-84)*z^0*T (D000001111 H) +
  (18)*z^2*T (D000000002 H)+(96)*z^1*T (D000000012 H) +
  (168)*z^0*T (D000000112 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht,na0b α β hi ht,naZ9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Ll 9
theorem nbl9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^7*T (D000001122 H)) =
  ((12)*z^1)*(D000000003 (T H))+((5)*z^4)*(D000000000 (T H)) +
  ((-24)*z^0)*(D000000013 (T H))+((-40)*z^3)*(D000000001 (T H)) +
  ((84)*z^2)*(D000000011 (T H))+((-56)*z^1)*(D000000111 (T H)) +
  ((14)*z^0)*(D000001111 (T H))+z^9*((5)*z^4*T (D000000000 H)+(25)*z^3*T (D000000001 H) +
  (44)*z^2*T (D000000011 H)+(28)*z^1*T (D000000111 H) +
  (-16)*z^2*T (D000000002 H)+(-80)*z^1*T (D000000012 H) +
  (-112)*z^0*T (D000000112 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht,na0b α β hi ht,naZ9 α β hi ht,na0J α β hi ht,na2T α β hi ht,nb3b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Ll 9
theorem nbl7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=672) Dp Dp)
 have eq:(672:Form k)*(z^7*T (D000000222 H)) =
  ((-45)*z^1)*(D000000003 (T H))+((-41)*z^4)*(D000000000 (T H)) +
  ((72)*z^0)*(D000000013 (T H))+((270)*z^3)*(D000000001 (T H)) +
  ((-540)*z^2)*(D000000011 (T H))+((420)*z^1)*(D000000111 (T H)) +
  ((-126)*z^0)*(D000001111 (T H))+z^9*((-10)*z^4*T (D000000000 H)+(-45)*z^3*T (D000000001 H) +
  (-36)*z^2*T (D000000011 H)+(84)*z^1*T (D000000111 H) +
  (126)*z^0*T (D000001111 H)+(36)*z^2*T (D000000002 H) +
  (288)*z^1*T (D000000012 H)+(504)*z^0*T (D000000112 H) +
  (144)*z^0*T (D000000022 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht,na0b α β hi ht,naZ9 α β hi ht,na0J α β hi ht,na2T α β hi ht,nb3b α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Ll 9
theorem nbl8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^7*T (D000001113 H)) =
  ((-9)*z^1)*(D000000003 (T H))+((-2)*z^4)*(D000000000 (T H)) +
  ((18)*z^2)*(D000000002 (T H))+((-12)*z^0)*(D000000022 (T H))+z^9*((5)*z^4*T (D000000000 H) +
  (30)*z^3*T (D000000001 H)+(72)*z^2*T (D000000011 H) +
  (84)*z^1*T (D000000111 H)+(42)*z^0*T (D000001111 H) +
  (36)*z^1*T (D000000003 H)+(144)*z^0*T (D000000013 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht,na11 α β hi ht,ndm9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000022 h₀) <+|> Ll 9
theorem nbl6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-7)∣T (D000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=7)
 apply strip_unit (small_unit (n:=2016) Dp Dp)
 have eq:(2016:Form k)*(z^7*T (D000000123 H)) =
  ((-24)*z^1)*(D000000003 (T H))+((7)*z^4)*(D000000000 (T H)) +
  ((48)*z^0)*(D000000013 (T H))+((45)*z^2)*(D000000002 (T H)) +
  ((-60)*z^3)*(D000000001 (T H))+((24)*z^0)*(D000000022 (T H)) +
  ((180)*z^2)*(D000000011 (T H))+((-168)*z^1)*(D000000111 (T H)) +
  ((42)*z^0)*(D000001111 (T H))+((-168)*z^1)*(D000000012 (T H)) +
  ((84)*z^0)*(D000000112 (T H))+z^9*((-10)*z^4*T (D000000000 H)+(-45)*z^3*T (D000000001 H) +
  (-84)*z^2*T (D000000011 H)+(-84)*z^1*T (D000000111 H) +
  (-42)*z^0*T (D000001111 H)+(24)*z^2*T (D000000002 H) +
  (48)*z^1*T (D000000012 H)+(-54)*z^1*T (D000000003 H) +
  (-144)*z^0*T (D000000013 H)+(-48)*z^0*T (D000000022 H)):=by
  rw[naA6 α β hi ht,na2R α β hi ht,na0b α β hi ht,na11 α β hi ht,naZ9 α β hi ht,ndm9 α β hi ht,na0J α β hi ht,na2T α β hi ht,nb3b α β hi ht,nbi1 α β hi ht,nm7S α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000022 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Rr (P000000012 h₀) <+|> Rr (P000000112 h₀) <+|> Ll 9
theorem nb4E(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=84) Dp Dp)
 have eq:(84:Form k)*(z^8*T (D0000111111 H)) =
  ((1)*z^1)*(D0000000003 (T H))+z^9*((-1)*z^5*T (D0000000000 H)+(-9)*z^4*T (D0000000001 H) +
  (-36)*z^3*T (D0000000011 H)+(-84)*z^2*T (D0000000111 H) +
  (-126)*z^1*T (D0000001111 H)+(-126)*z^0*T (D0000011111 H)):=by
  rw[naN6 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Ll 9
theorem nb4B(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=420) Dp Dp)
 have eq:(420:Form k)*(z^8*T (D0000011112 H)) =
  ((1)*z^1)*(D0000000003 (T H))+((-3)*z^0)*(D0000000013 (T H))+z^9*((2)*z^5*T (D0000000000 H) +
  (15)*z^4*T (D0000000001 H)+(48)*z^3*T (D0000000011 H) +
  (84)*z^2*T (D0000000111 H)+(84)*z^1*T (D0000001111 H) +
  (42)*z^0*T (D0000011111 H)+(-6)*z^3*T (D0000000002 H) +
  (-48)*z^2*T (D0000000012 H)+(-168)*z^1*T (D0000000112 H) +
  (-336)*z^0*T (D0000001112 H)):=by
  rw[naN6 α β hi ht,nbi0 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000013 h₀) <+|> Ll 9
theorem nb4z(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=336) Dp Dp)
 have eq:(336:Form k)*(z^8*T (D0000001122 H)) =
  ((1)*z^1)*(D0000000003 (T H))+((-6)*z^0)*(D0000000013 (T H)) +
  ((3)*z^2)*(D0000000011 (T H))+z^9*((2)*z^5*T (D0000000000 H)+(15)*z^4*T (D0000000001 H) +
  (48)*z^3*T (D0000000011 H)+(84)*z^2*T (D0000000111 H) +
  (84)*z^1*T (D0000001111 H)+(42)*z^0*T (D0000011111 H) +
  (-12)*z^1*T (D0000000022 H)+(-96)*z^0*T (D0000000122 H)):=by
  rw[naN6 α β hi ht,nbi0 α β hi ht,na5K α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000011 h₀) <+|> Ll 9
theorem nb4w(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=96) Dp Dp)
 have eq:(96:Form k)*(z^8*T (D0000000222 H)) =
  ((4)*z^1)*(D0000000003 (T H))+((-36)*z^0)*(D0000000013 (T H)) +
  ((27)*z^2)*(D0000000011 (T H))+((-12)*z^1)*(D0000000111 (T H))+z^9*((17)*z^5*T (D0000000000 H) +
  (120)*z^4*T (D0000000001 H)+(360)*z^3*T (D0000000011 H) +
  (588)*z^2*T (D0000000111 H)+(546)*z^1*T (D0000001111 H) +
  (252)*z^0*T (D0000011111 H)+(-36)*z^3*T (D0000000002 H) +
  (-216)*z^2*T (D0000000012 H)+(-504)*z^1*T (D0000000112 H) +
  (-504)*z^0*T (D0000001112 H)+(36)*z^1*T (D0000000022 H) +
  (144)*z^0*T (D0000000122 H)):=by
  rw[naN6 α β hi ht,nbi0 α β hi ht,na5K α β hi ht,nb29 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Ll 9
theorem nb4y(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=504) Dp Dp)
 have eq:(504:Form k)*(z^8*T (D0000001113 H)) =
  ((-1)*z^1)*(D0000000003 (T H))+((1)*z^2)*(D0000000002 (T H))+z^9*((-6)*z^2*T (D0000000003 H) +
  (-54)*z^1*T (D0000000013 H)+(-216)*z^0*T (D0000000113 H)):=by
  rw[naN6 α β hi ht,na5J α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000002 h₀) <+|> Ll 9
theorem nb4v(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D0000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=288) Dp Dp)
 have eq:(288:Form k)*(z^8*T (D0000000123 H)) =
  ((-2)*z^1)*(D0000000003 (T H))+((3)*z^0)*(D0000000013 (T H)) +
  ((2)*z^2)*(D0000000002 (T H))+((-3)*z^1)*(D0000000012 (T H))+z^9*((6)*z^2*T (D0000000003 H) +
  (36)*z^1*T (D0000000013 H)+(72)*z^0*T (D0000000113 H) +
  (-36)*z^0*T (D0000000023 H)):=by
  rw[naN6 α β hi ht,nbi0 α β hi ht,na5J α β hi ht,nb28 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P0000000003 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000002 h₀) <+|> Rr (P0000000012 h₀) <+|> Ll 9
theorem nb4A(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000111111 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=210) Dp Dp)
 have eq:(210:Form k)*(z^8*T (D00000111111 H)) =
  ((1)*z^0)*(D00000000003 (T H))+z^9*((-1)*z^5*T (D00000000000 H)+(-10)*z^4*T (D00000000001 H) +
  (-45)*z^3*T (D00000000011 H)+(-120)*z^2*T (D00000000111 H) +
  (-210)*z^1*T (D00000001111 H)+(-252)*z^0*T (D00000011111 H)):=by
  rw[na2S α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Ll 9
theorem nb4x(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000011112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=420) Dp Dp)
 have eq:(420:Form k)*(z^8*T (D00000011112 H)) =
  ((1)*z^0)*(D00000000003 (T H))+((-1)*z^2)*(D00000000001 (T H))+z^9*((-2)*z^3*T (D00000000002 H) +
  (-20)*z^2*T (D00000000012 H)+(-90)*z^1*T (D00000000112 H) +
  (-240)*z^0*T (D00000001112 H)):=by
  rw[na2S α β hi ht,nbh9 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Rr (P00000000001 h₀) <+|> Ll 9
theorem nbl5(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have eq:(720:Form k)*(z^8*T (D00000001122 H)) =
  ((4)*z^0)*(D00000000003 (T H))+((-6)*z^2)*(D00000000001 (T H)) +
  ((5)*z^1)*(D00000000011 (T H))+z^9*((-3)*z^5*T (D00000000000 H)+(-25)*z^4*T (D00000000001 H) +
  (-90)*z^3*T (D00000000011 H)+(-180)*z^2*T (D00000000111 H) +
  (-210)*z^1*T (D00000001111 H)+(-126)*z^0*T (D00000011111 H) +
  (8)*z^3*T (D00000000002 H)+(60)*z^2*T (D00000000012 H) +
  (180)*z^1*T (D00000000112 H)+(240)*z^0*T (D00000001112 H) +
  (-20)*z^1*T (D00000000022 H)+(-180)*z^0*T (D00000000122 H)):=by
  rw[na2S α β hi ht,nbh9 α β hi ht,ndm8 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Rr (P00000000001 h₀) <+|> Rr (P00000000011 h₀) <+|> Ll 9
theorem nbl3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=120) Dp Dp)
 have eq:(120:Form k)*(z^8*T (D00000000222 H)) =
  ((15)*z^0)*(D00000000003 (T H))+((-27)*z^2)*(D00000000001 (T H)) +
  ((35)*z^1)*(D00000000011 (T H))+((-15)*z^0)*(D00000000111 (T H))+z^9*((-8)*z^5*T (D00000000000 H) +
  (-75)*z^4*T (D00000000001 H)+(-300)*z^3*T (D00000000011 H) +
  (-660)*z^2*T (D00000000111 H)+(-840)*z^1*T (D00000001111 H) +
  (-546)*z^0*T (D00000011111 H)+(-4)*z^3*T (D00000000002 H) +
  (90)*z^1*T (D00000000112 H)+(240)*z^0*T (D00000001112 H) +
  (40)*z^1*T (D00000000022 H)+(180)*z^0*T (D00000000122 H)):=by
  rw[na2S α β hi ht,nbh9 α β hi ht,ndm8 α β hi ht,nm7R α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Rr (P00000000001 h₀) <+|> Rr (P00000000011 h₀) <+|> Rr (P00000000111 h₀) <+|> Ll 9
theorem nbl4(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000001113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=720) Dp Dp)
 have eq:(720:Form k)*(z^8*T (D00000001113 H)) =
  ((-1)*z^0)*(D00000000003 (T H))+((1)*z^1)*(D00000000002 (T H))+z^9*((-6)*z^2*T (D00000000003 H) +
  (-60)*z^1*T (D00000000013 H)+(-270)*z^0*T (D00000000113 H)):=by
  rw[na2S α β hi ht,ndm7 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Rr (P00000000002 h₀) <+|> Ll 9
theorem nbl2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 9-8)∣T (D00000000123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
 apply cancel_line (m:=min m 9) (w:=8)
 apply strip_unit (small_unit (n:=1080) Dp Dp)
 have eq:(1080:Form k)*(z^8*T (D00000000123 H)) =
  ((-9)*z^0)*(D00000000003 (T H))+((7)*z^1)*(D00000000002 (T H)) +
  ((6)*z^2)*(D00000000001 (T H))+((-10)*z^0)*(D00000000012 (T H))+z^9*((6)*z^5*T (D00000000000 H) +
  (50)*z^4*T (D00000000001 H)+(180)*z^3*T (D00000000011 H) +
  (360)*z^2*T (D00000000111 H)+(420)*z^1*T (D00000001111 H) +
  (252)*z^0*T (D00000011111 H)+(18)*z^2*T (D00000000003 H) +
  (120)*z^1*T (D00000000013 H)+(270)*z^0*T (D00000000113 H) +
  (-8)*z^3*T (D00000000002 H)+(-60)*z^2*T (D00000000012 H) +
  (-180)*z^1*T (D00000000112 H)+(-240)*z^0*T (D00000001112 H) +
  (-120)*z^0*T (D00000000023 H)):=by
  rw[na2S α β hi ht,ndm7 α β hi ht,nbh9 α β hi ht,nm7Q α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00000000003 h₀) <+|> Rr (P00000000002 h₀) <+|> Rr (P00000000001 h₀) <+|> Rr (P00000000012 h₀) <+|> Ll 9
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
