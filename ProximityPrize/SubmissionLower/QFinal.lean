import ProximityPrize.SubmissionLower.Slateord8_17
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.Slateord7_10

set_option linter.all false
set_option Elab.async false

section UnitQFinal
section
local notation "Dq" => MvPolynomial.pderiv
local notation "Pq" => Aster71.Contact.partial_local
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => Dq 0 x
local notation "D1" x:max => Dq 1 x
local notation "D2" x:max => Dq 2 x
local notation "D3" x:max => Dq 3 x
local notation "D00" x:max => Dq 0 (D0 x)
local notation "D01" x:max => Dq 0 (D1 x)
local notation "D02" x:max => Dq 0 (D2 x)
local notation "D03" x:max => Dq 0 (D3 x)
local notation "D11" x:max => Dq 1 (D1 x)
local notation "D12" x:max => Dq 1 (D2 x)
local notation "D13" x:max => Dq 1 (D3 x)
local notation "D22" x:max => Dq 2 (D2 x)
local notation "D23" x:max => Dq 2 (D3 x)
local notation "D33" x:max => Dq 3 (D3 x)
local notation "D000" x:max => Dq 0 (D00 x)
local notation "D001" x:max => Dq 0 (D01 x)
local notation "D002" x:max => Dq 0 (D02 x)
local notation "D003" x:max => Dq 0 (D03 x)
local notation "D011" x:max => Dq 0 (D11 x)
local notation "D012" x:max => Dq 0 (D12 x)
local notation "D013" x:max => Dq 0 (D13 x)
local notation "D022" x:max => Dq 0 (D22 x)
local notation "D023" x:max => Dq 0 (D23 x)
local notation "D033" x:max => Dq 0 (D33 x)
local notation "D111" x:max => Dq 1 (D11 x)
local notation "D112" x:max => Dq 1 (D12 x)
local notation "D113" x:max => Dq 1 (D13 x)
local notation "D122" x:max => Dq 1 (D22 x)
local notation "D123" x:max => Dq 1 (D23 x)
local notation "D133" x:max => Dq 1 (D33 x)
local notation "D222" x:max => Dq 2 (D22 x)
local notation "D223" x:max => Dq 2 (D23 x)
local notation "D233" x:max => Dq 2 (D33 x)
local notation "D333" x:max => Dq 3 (D33 x)
local notation "D0000" x:max => Dq 0 (D000 x)
local notation "D0001" x:max => Dq 0 (D001 x)
local notation "D0002" x:max => Dq 0 (D002 x)
local notation "D0003" x:max => Dq 0 (D003 x)
local notation "D0011" x:max => Dq 0 (D011 x)
local notation "D0012" x:max => Dq 0 (D012 x)
local notation "D0013" x:max => Dq 0 (D013 x)
local notation "D0022" x:max => Dq 0 (D022 x)
local notation "D0023" x:max => Dq 0 (D023 x)
local notation "D0033" x:max => Dq 0 (D033 x)
local notation "D0111" x:max => Dq 0 (D111 x)
local notation "D0112" x:max => Dq 0 (D112 x)
local notation "D0113" x:max => Dq 0 (D113 x)
local notation "D0122" x:max => Dq 0 (D122 x)
local notation "D0123" x:max => Dq 0 (D123 x)
local notation "D0222" x:max => Dq 0 (D222 x)
local notation "D1111" x:max => Dq 1 (D111 x)
local notation "D1112" x:max => Dq 1 (D112 x)
local notation "D1113" x:max => Dq 1 (D113 x)
local notation "D1122" x:max => Dq 1 (D122 x)
local notation "D1123" x:max => Dq 1 (D123 x)
local notation "D1222" x:max => Dq 1 (D222 x)
local notation "D2222" x:max => Dq 2 (D222 x)
local notation "D00000" x:max => Dq 0 (D0000 x)
local notation "D00001" x:max => Dq 0 (D0001 x)
local notation "D00002" x:max => Dq 0 (D0002 x)
local notation "D00003" x:max => Dq 0 (D0003 x)
local notation "D00011" x:max => Dq 0 (D0011 x)
local notation "D00012" x:max => Dq 0 (D0012 x)
local notation "D00013" x:max => Dq 0 (D0013 x)
local notation "D00022" x:max => Dq 0 (D0022 x)
local notation "D00023" x:max => Dq 0 (D0023 x)
local notation "D00033" x:max => Dq 0 (D0033 x)
local notation "D00111" x:max => Dq 0 (D0111 x)
local notation "D00112" x:max => Dq 0 (D0112 x)
local notation "D00113" x:max => Dq 0 (D0113 x)
local notation "D00122" x:max => Dq 0 (D0122 x)
local notation "D00123" x:max => Dq 0 (D0123 x)
local notation "D00222" x:max => Dq 0 (D0222 x)
local notation "D01111" x:max => Dq 0 (D1111 x)
local notation "D01112" x:max => Dq 0 (D1112 x)
local notation "D01113" x:max => Dq 0 (D1113 x)
local notation "D01122" x:max => Dq 0 (D1122 x)
local notation "D11111" x:max => Dq 1 (D1111 x)
local notation "D11112" x:max => Dq 1 (D1112 x)
local notation "D11113" x:max => Dq 1 (D1113 x)
local notation "D11122" x:max => Dq 1 (D1122 x)
local notation "D000000" x:max => Dq 0 (D00000 x)
local notation "D000001" x:max => Dq 0 (D00001 x)
local notation "D000002" x:max => Dq 0 (D00002 x)
local notation "D000003" x:max => Dq 0 (D00003 x)
local notation "D000011" x:max => Dq 0 (D00011 x)
local notation "D000012" x:max => Dq 0 (D00012 x)
local notation "D000013" x:max => Dq 0 (D00013 x)
local notation "D000022" x:max => Dq 0 (D00022 x)
local notation "D000023" x:max => Dq 0 (D00023 x)
local notation "D000033" x:max => Dq 0 (D00033 x)
local notation "D000111" x:max => Dq 0 (D00111 x)
local notation "D000112" x:max => Dq 0 (D00112 x)
local notation "D000113" x:max => Dq 0 (D00113 x)
local notation "D000122" x:max => Dq 0 (D00122 x)
local notation "D000123" x:max => Dq 0 (D00123 x)
local notation "D000222" x:max => Dq 0 (D00222 x)
local notation "D001111" x:max => Dq 0 (D01111 x)
local notation "D001112" x:max => Dq 0 (D01112 x)
local notation "D001113" x:max => Dq 0 (D01113 x)
local notation "D001122" x:max => Dq 0 (D01122 x)
local notation "D011111" x:max => Dq 0 (D11111 x)
local notation "D011112" x:max => Dq 0 (D11112 x)
local notation "D111111" x:max => Dq 1 (D11111 x)
local notation "D111112" x:max => Dq 1 (D11112 x)
local notation "D0000000" x:max => Dq 0 (D000000 x)
local notation "D0000001" x:max => Dq 0 (D000001 x)
local notation "D0000002" x:max => Dq 0 (D000002 x)
local notation "D0000003" x:max => Dq 0 (D000003 x)
local notation "D0000011" x:max => Dq 0 (D000011 x)
local notation "D0000012" x:max => Dq 0 (D000012 x)
local notation "D0000013" x:max => Dq 0 (D000013 x)
local notation "D0000022" x:max => Dq 0 (D000022 x)
local notation "D0000023" x:max => Dq 0 (D000023 x)
local notation "D0000033" x:max => Dq 0 (D000033 x)
local notation "D0000111" x:max => Dq 0 (D000111 x)
local notation "D0000112" x:max => Dq 0 (D000112 x)
local notation "D0000113" x:max => Dq 0 (D000113 x)
local notation "D0000122" x:max => Dq 0 (D000122 x)
local notation "D0000123" x:max => Dq 0 (D000123 x)
local notation "D0000222" x:max => Dq 0 (D000222 x)
local notation "D0001111" x:max => Dq 0 (D001111 x)
local notation "D0001112" x:max => Dq 0 (D001112 x)
local notation "D0001113" x:max => Dq 0 (D001113 x)
local notation "D0001122" x:max => Dq 0 (D001122 x)
local notation "D0011111" x:max => Dq 0 (D011111 x)
local notation "D0011112" x:max => Dq 0 (D011112 x)
local notation "D0111111" x:max => Dq 0 (D111111 x)
local notation "D1111111" x:max => Dq 1 (D111111 x)
local notation "D00000000" x:max => Dq 0 (D0000000 x)
local notation "D00000001" x:max => Dq 0 (D0000001 x)
local notation "D00000002" x:max => Dq 0 (D0000002 x)
local notation "D00000003" x:max => Dq 0 (D0000003 x)
local notation "D00000011" x:max => Dq 0 (D0000011 x)
local notation "D00000012" x:max => Dq 0 (D0000012 x)
local notation "D00000013" x:max => Dq 0 (D0000013 x)
local notation "D00000022" x:max => Dq 0 (D0000022 x)
local notation "D00000023" x:max => Dq 0 (D0000023 x)
local notation "D00000033" x:max => Dq 0 (D0000033 x)
local notation "D00000111" x:max => Dq 0 (D0000111 x)
local notation "D00000112" x:max => Dq 0 (D0000112 x)
local notation "D00000113" x:max => Dq 0 (D0000113 x)
local notation "D00000122" x:max => Dq 0 (D0000122 x)
local notation "D00000123" x:max => Dq 0 (D0000123 x)
local notation "D00000222" x:max => Dq 0 (D0000222 x)
local notation "D00001111" x:max => Dq 0 (D0001111 x)
local notation "D00001112" x:max => Dq 0 (D0001112 x)
local notation "D00001113" x:max => Dq 0 (D0001113 x)
local notation "D00001122" x:max => Dq 0 (D0001122 x)
local notation "D00011111" x:max => Dq 0 (D0011111 x)
local notation "D00011112" x:max => Dq 0 (D0011112 x)
local notation "D00111111" x:max => Dq 0 (D0111111 x)
local notation "D000000000" x:max => Dq 0 (D00000000 x)
local notation "D000000001" x:max => Dq 0 (D00000001 x)
local notation "D000000002" x:max => Dq 0 (D00000002 x)
local notation "D000000003" x:max => Dq 0 (D00000003 x)
local notation "D000000011" x:max => Dq 0 (D00000011 x)
local notation "D000000012" x:max => Dq 0 (D00000012 x)
local notation "D000000013" x:max => Dq 0 (D00000013 x)
local notation "D000000022" x:max => Dq 0 (D00000022 x)
local notation "D000000023" x:max => Dq 0 (D00000023 x)
local notation "D000000033" x:max => Dq 0 (D00000033 x)
local notation "D000000111" x:max => Dq 0 (D00000111 x)
local notation "D000000112" x:max => Dq 0 (D00000112 x)
local notation "D000000113" x:max => Dq 0 (D00000113 x)
local notation "D000000122" x:max => Dq 0 (D00000122 x)
local notation "D000000123" x:max => Dq 0 (D00000123 x)
local notation "D000000222" x:max => Dq 0 (D00000222 x)
local notation "D000001111" x:max => Dq 0 (D00001111 x)
local notation "D000001112" x:max => Dq 0 (D00001112 x)
local notation "D000001113" x:max => Dq 0 (D00001113 x)
local notation "D000001122" x:max => Dq 0 (D00001122 x)
local notation "D000011111" x:max => Dq 0 (D00011111 x)
local notation "D000011112" x:max => Dq 0 (D00011112 x)
local notation "D000111111" x:max => Dq 0 (D00111111 x)
local notation "D0000000000" x:max => Dq 0 (D000000000 x)
local notation "D0000000001" x:max => Dq 0 (D000000001 x)
local notation "D0000000002" x:max => Dq 0 (D000000002 x)
local notation "D0000000003" x:max => Dq 0 (D000000003 x)
local notation "D0000000011" x:max => Dq 0 (D000000011 x)
local notation "D0000000012" x:max => Dq 0 (D000000012 x)
local notation "D0000000013" x:max => Dq 0 (D000000013 x)
local notation "D0000000022" x:max => Dq 0 (D000000022 x)
local notation "D0000000023" x:max => Dq 0 (D000000023 x)
local notation "D0000000033" x:max => Dq 0 (D000000033 x)
local notation "D0000000111" x:max => Dq 0 (D000000111 x)
local notation "D0000000112" x:max => Dq 0 (D000000112 x)
local notation "D0000000113" x:max => Dq 0 (D000000113 x)
local notation "D0000000122" x:max => Dq 0 (D000000122 x)
local notation "D0000000123" x:max => Dq 0 (D000000123 x)
local notation "D0000000222" x:max => Dq 0 (D000000222 x)
local notation "D0000001111" x:max => Dq 0 (D000001111 x)
local notation "D0000001112" x:max => Dq 0 (D000001112 x)
local notation "D0000001113" x:max => Dq 0 (D000001113 x)
local notation "D0000001122" x:max => Dq 0 (D000001122 x)
local notation "D0000011111" x:max => Dq 0 (D000011111 x)
local notation "D0000011112" x:max => Dq 0 (D000011112 x)
local notation "D0000111111" x:max => Dq 0 (D000111111 x)
local notation "P0" x:max => Pq 0 x
local notation "P1" x:max => Pq 1 x
local notation "P2" x:max => Pq 2 x
local notation "P3" x:max => Pq 3 x
local notation "P00" x:max => Pq 0 (P0 x)
local notation "P01" x:max => Pq 0 (P1 x)
local notation "P02" x:max => Pq 0 (P2 x)
local notation "P03" x:max => Pq 0 (P3 x)
local notation "P11" x:max => Pq 1 (P1 x)
local notation "P12" x:max => Pq 1 (P2 x)
local notation "P13" x:max => Pq 1 (P3 x)
local notation "P22" x:max => Pq 2 (P2 x)
local notation "P23" x:max => Pq 2 (P3 x)
local notation "P000" x:max => Pq 0 (P00 x)
local notation "P001" x:max => Pq 0 (P01 x)
local notation "P002" x:max => Pq 0 (P02 x)
local notation "P003" x:max => Pq 0 (P03 x)
local notation "P011" x:max => Pq 0 (P11 x)
local notation "P012" x:max => Pq 0 (P12 x)
local notation "P013" x:max => Pq 0 (P13 x)
local notation "P022" x:max => Pq 0 (P22 x)
local notation "P023" x:max => Pq 0 (P23 x)
local notation "P111" x:max => Pq 1 (P11 x)
local notation "P112" x:max => Pq 1 (P12 x)
local notation "P113" x:max => Pq 1 (P13 x)
local notation "P122" x:max => Pq 1 (P22 x)
local notation "P0000" x:max => Pq 0 (P000 x)
local notation "P0001" x:max => Pq 0 (P001 x)
local notation "P0002" x:max => Pq 0 (P002 x)
local notation "P0003" x:max => Pq 0 (P003 x)
local notation "P0011" x:max => Pq 0 (P011 x)
local notation "P0012" x:max => Pq 0 (P012 x)
local notation "P0013" x:max => Pq 0 (P013 x)
local notation "P0022" x:max => Pq 0 (P022 x)
local notation "P0023" x:max => Pq 0 (P023 x)
local notation "P0111" x:max => Pq 0 (P111 x)
local notation "P0112" x:max => Pq 0 (P112 x)
local notation "P0113" x:max => Pq 0 (P113 x)
local notation "P0122" x:max => Pq 0 (P122 x)
local notation "P1111" x:max => Pq 1 (P111 x)
local notation "P1112" x:max => Pq 1 (P112 x)
local notation "P00000" x:max => Pq 0 (P0000 x)
local notation "P00001" x:max => Pq 0 (P0001 x)
local notation "P00002" x:max => Pq 0 (P0002 x)
local notation "P00003" x:max => Pq 0 (P0003 x)
local notation "P00011" x:max => Pq 0 (P0011 x)
local notation "P00012" x:max => Pq 0 (P0012 x)
local notation "P00013" x:max => Pq 0 (P0013 x)
local notation "P00022" x:max => Pq 0 (P0022 x)
local notation "P00023" x:max => Pq 0 (P0023 x)
local notation "P00111" x:max => Pq 0 (P0111 x)
local notation "P00112" x:max => Pq 0 (P0112 x)
local notation "P00113" x:max => Pq 0 (P0113 x)
local notation "P00122" x:max => Pq 0 (P0122 x)
local notation "P01111" x:max => Pq 0 (P1111 x)
local notation "P01112" x:max => Pq 0 (P1112 x)
local notation "P11111" x:max => Pq 1 (P1111 x)
local notation "P000000" x:max => Pq 0 (P00000 x)
local notation "P000001" x:max => Pq 0 (P00001 x)
local notation "P000002" x:max => Pq 0 (P00002 x)
local notation "P000003" x:max => Pq 0 (P00003 x)
local notation "P000011" x:max => Pq 0 (P00011 x)
local notation "P000012" x:max => Pq 0 (P00012 x)
local notation "P000013" x:max => Pq 0 (P00013 x)
local notation "P000022" x:max => Pq 0 (P00022 x)
local notation "P000111" x:max => Pq 0 (P00111 x)
local notation "P000112" x:max => Pq 0 (P00112 x)
local notation "P001111" x:max => Pq 0 (P01111 x)
local notation "P0000000" x:max => Pq 0 (P000000 x)
local notation "P0000001" x:max => Pq 0 (P000001 x)
local notation "P0000002" x:max => Pq 0 (P000002 x)
local notation "P0000003" x:max => Pq 0 (P000003 x)
local notation "P0000011" x:max => Pq 0 (P000011 x)
local notation "P0000012" x:max => Pq 0 (P000012 x)
local notation "P0000013" x:max => Pq 0 (P000013 x)
local notation "P0000022" x:max => Pq 0 (P000022 x)
local notation "P0000111" x:max => Pq 0 (P000111 x)
local notation "P0000112" x:max => Pq 0 (P000112 x)
local notation "P0001111" x:max => Pq 0 (P001111 x)
local notation "P00000000" x:max => Pq 0 (P0000000 x)
local notation "P00000001" x:max => Pq 0 (P0000001 x)
local notation "P00000002" x:max => Pq 0 (P0000002 x)
local notation "P00000003" x:max => Pq 0 (P0000003 x)
local notation "P00000011" x:max => Pq 0 (P0000011 x)
local notation "P00000012" x:max => Pq 0 (P0000012 x)
local notation "P00000013" x:max => Pq 0 (P0000013 x)
local notation "P00000022" x:max => Pq 0 (P0000022 x)
local notation "P00000111" x:max => Pq 0 (P0000111 x)
local notation "P00000112" x:max => Pq 0 (P0000112 x)
local notation "P00001111" x:max => Pq 0 (P0001111 x)
local notation "P000000000" x:max => Pq 0 (P00000000 x)
local notation "P000000001" x:max => Pq 0 (P00000001 x)
local notation "P000000002" x:max => Pq 0 (P00000002 x)
local notation "P000000003" x:max => Pq 0 (P00000003 x)
local notation "P000000011" x:max => Pq 0 (P00000011 x)
local notation "P000000012" x:max => Pq 0 (P00000012 x)
local notation "P000000013" x:max => Pq 0 (P00000013 x)
local notation "P000000022" x:max => Pq 0 (P00000022 x)
local notation "P000000111" x:max => Pq 0 (P00000111 x)
local notation "P000000112" x:max => Pq 0 (P00000112 x)
local notation "P000001111" x:max => Pq 0 (P00001111 x)
local notation "P0000000000" x:max => Pq 0 (P000000000 x)
local notation "P0000000001" x:max => Pq 0 (P000000001 x)
local notation "P0000000002" x:max => Pq 0 (P000000002 x)
local notation "P0000000003" x:max => Pq 0 (P000000003 x)
local notation "P0000000011" x:max => Pq 0 (P000000011 x)
local notation "P0000000012" x:max => Pq 0 (P000000012 x)
local notation "P0000000013" x:max => Pq 0 (P000000013 x)
local notation "P0000000022" x:max => Pq 0 (P000000022 x)
local notation "P0000000111" x:max => Pq 0 (P000000111 x)
local notation "P0000000112" x:max => Pq 0 (P000000112 x)
local notation "P0000001111" x:max => Pq 0 (P000001111 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" m:max n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _

section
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem flip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem flip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem flip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem flip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem flip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem die1111111 (hi : Raw.index H≤6) : (D1111111 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112 (hi : Raw.index H≤6) : (D111112 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122 (hi : Raw.index H≤6) : (D11122 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222 (hi : Raw.index H≤6) : (D1222 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222 (hi : Raw.index H≤6) : (D2222 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113 (hi : Raw.index H≤6) : (D11113 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123 (hi : Raw.index H≤6) : (D1123 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem die223 (hi : Raw.index H≤6) : (D223 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
private theorem die133 (hi : Raw.index H≤6) : (D133 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem die233 (hi : Raw.index H≤6) : (D233 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem die333 (hi : Raw.index H≤6) : (D333 H)=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
theorem expand0 (hi : Raw.index H≤6) :
    (D0 (T H)) =
    (1)*z^1*T (D0 H) +
    (1)*T (D1 H) := by
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand3 (hi : Raw.index H≤6) :
    (D3 (T H)) =
    (1)*z^4*T (D0 H) := by
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand2 (hi : Raw.index H≤6) :
    (D2 (T H)) =
    (1)*z^3*T (D0 H) +
    (6)*T (D3 H) := by
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand1 (hi : Raw.index H≤6) :
    (D1 (T H)) =
    (1)*z^2*T (D0 H) +
    (-2)*T (D2 H) := by
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00 (hi : Raw.index H≤6) :
    (D00 (T H)) =
    (1)*z^2*T (D00 H) +
    (2)*z^1*T (D01 H) +
    (1)*T (D11 H) := by
  rw [expand0 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand03 (hi : Raw.index H≤6) :
    (D03 (T H)) =
    (1)*z^5*T (D00 H) +
    (1)*z^4*T (D01 H) := by
  rw [expand3 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand02 (hi : Raw.index H≤6) :
    (D02 (T H)) =
    (1)*z^4*T (D00 H) +
    (1)*z^3*T (D01 H) +
    (6)*z^1*T (D03 H) +
    (6)*T (D13 H) := by
  rw [expand2 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand23 (hi : Raw.index H≤6) :
    (D23 (T H)) =
    (1)*z^7*T (D00 H) +
    (6)*z^4*T (D03 H) := by
  rw [expand3 α β hi]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand22 (hi : Raw.index H≤6) :
    (D22 (T H)) =
    (1)*z^6*T (D00 H) +
    (12)*z^3*T (D03 H) +
    (36)*T (D33 H) := by
  rw [expand2 α β hi]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand01 (hi : Raw.index H≤6) :
    (D01 (T H)) =
    (1)*z^3*T (D00 H) +
    (1)*z^2*T (D01 H) +
    (-2)*z^1*T (D02 H) +
    (-2)*T (D12 H) := by
  rw [expand1 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand13 (hi : Raw.index H≤6) :
    (D13 (T H)) =
    (1)*z^6*T (D00 H) +
    (-2)*z^4*T (D02 H) := by
  rw [expand3 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand12 (hi : Raw.index H≤6) :
    (D12 (T H)) =
    (1)*z^5*T (D00 H) +
    (-2)*z^3*T (D02 H) +
    (6)*z^2*T (D03 H) +
    (-12)*T (D23 H) := by
  rw [expand2 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand11 (hi : Raw.index H≤6) :
    (D11 (T H)) =
    (1)*z^4*T (D00 H) +
    (-4)*z^2*T (D02 H) +
    (4)*T (D22 H) := by
  rw [expand1 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand000 (hi : Raw.index H≤6) :
    (D000 (T H)) =
    (1)*z^3*T (D000 H) +
    (3)*z^2*T (D001 H) +
    (3)*z^1*T (D011 H) +
    (1)*T (D111 H) := by
  rw [expand00 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand003 (hi : Raw.index H≤6) :
    (D003 (T H)) =
    (1)*z^6*T (D000 H) +
    (2)*z^5*T (D001 H) +
    (1)*z^4*T (D011 H) := by
  rw [expand03 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand002 (hi : Raw.index H≤6) :
    (D002 (T H)) =
    (1)*z^5*T (D000 H) +
    (2)*z^4*T (D001 H) +
    (1)*z^3*T (D011 H) +
    (6)*z^2*T (D003 H) +
    (12)*z^1*T (D013 H) +
    (6)*T (D113 H) := by
  rw [expand02 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand023 (hi : Raw.index H≤6) :
    (D023 (T H)) =
    (1)*z^8*T (D000 H) +
    (1)*z^7*T (D001 H) +
    (6)*z^5*T (D003 H) +
    (6)*z^4*T (D013 H) := by
  rw [expand23 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand022 (hi : Raw.index H≤6) :
    (D022 (T H)) =
    (1)*z^7*T (D000 H) +
    (1)*z^6*T (D001 H) +
    (12)*z^4*T (D003 H) +
    (12)*z^3*T (D013 H) +
    (36)*z^1*T (D033 H) := by
  rw [expand22 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
  all_goals ring1

theorem expand001 (hi : Raw.index H≤6) :
    (D001 (T H)) =
    (1)*z^4*T (D000 H) +
    (2)*z^3*T (D001 H) +
    (1)*z^2*T (D011 H) +
    (-2)*z^2*T (D002 H) +
    (-4)*z^1*T (D012 H) +
    (-2)*T (D112 H) := by
  rw [expand01 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand013 (hi : Raw.index H≤6) :
    (D013 (T H)) =
    (1)*z^7*T (D000 H) +
    (1)*z^6*T (D001 H) +
    (-2)*z^5*T (D002 H) +
    (-2)*z^4*T (D012 H) := by
  rw [expand13 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand012 (hi : Raw.index H≤6) :
    (D012 (T H)) =
    (1)*z^6*T (D000 H) +
    (1)*z^5*T (D001 H) +
    (-2)*z^4*T (D002 H) +
    (-2)*z^3*T (D012 H) +
    (6)*z^3*T (D003 H) +
    (6)*z^2*T (D013 H) +
    (-12)*z^1*T (D023 H) +
    (-12)*T (D123 H) := by
  rw [expand12 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand122 (hi : Raw.index H≤6) :
    (D122 (T H)) =
    (1)*z^8*T (D000 H) +
    (-2)*z^6*T (D002 H) +
    (12)*z^5*T (D003 H) +
    (-24)*z^3*T (D023 H) +
    (36)*z^2*T (D033 H) := by
  rw [expand22 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
  all_goals ring1

theorem expand011 (hi : Raw.index H≤6) :
    (D011 (T H)) =
    (1)*z^5*T (D000 H) +
    (1)*z^4*T (D001 H) +
    (-4)*z^3*T (D002 H) +
    (-4)*z^2*T (D012 H) +
    (4)*z^1*T (D022 H) +
    (4)*T (D122 H) := by
  rw [expand11 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand113 (hi : Raw.index H≤6) :
    (D113 (T H)) =
    (1)*z^8*T (D000 H) +
    (-4)*z^6*T (D002 H) +
    (4)*z^4*T (D022 H) := by
  rw [expand13 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand112 (hi : Raw.index H≤6) :
    (D112 (T H)) =
    (1)*z^7*T (D000 H) +
    (-4)*z^5*T (D002 H) +
    (4)*z^3*T (D022 H) +
    (6)*z^4*T (D003 H) +
    (-24)*z^2*T (D023 H) := by
  rw [expand12 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

theorem expand111 (hi : Raw.index H≤6) :
    (D111 (T H)) =
    (1)*z^6*T (D000 H) +
    (-6)*z^4*T (D002 H) +
    (12)*z^2*T (D022 H) +
    (-8)*T (D222 H) := by
  rw [expand11 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0000 (hi : Raw.index H≤6) :
    (D0000 (T H)) =
    (1)*z^4*T (D0000 H) +
    (4)*z^3*T (D0001 H) +
    (6)*z^2*T (D0011 H) +
    (4)*z^1*T (D0111 H) +
    (1)*T (D1111 H) := by
  rw [expand000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0003 (hi : Raw.index H≤6) :
    (D0003 (T H)) =
    (1)*z^7*T (D0000 H) +
    (3)*z^6*T (D0001 H) +
    (3)*z^5*T (D0011 H) +
    (1)*z^4*T (D0111 H) := by
  rw [expand003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0002 (hi : Raw.index H≤6) :
    (D0002 (T H)) =
    (1)*z^6*T (D0000 H) +
    (3)*z^5*T (D0001 H) +
    (3)*z^4*T (D0011 H) +
    (1)*z^3*T (D0111 H) +
    (6)*z^3*T (D0003 H) +
    (18)*z^2*T (D0013 H) +
    (18)*z^1*T (D0113 H) +
    (6)*T (D1113 H) := by
  rw [expand002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0023 (hi : Raw.index H≤6) :
    (D0023 (T H)) =
    (1)*z^9*T (D0000 H) +
    (2)*z^8*T (D0001 H) +
    (1)*z^7*T (D0011 H) +
    (6)*z^6*T (D0003 H) +
    (12)*z^5*T (D0013 H) +
    (6)*z^4*T (D0113 H) := by
  rw [expand023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0022 (hi : Raw.index H≤6) :
    (D0022 (T H)) =
    (1)*z^8*T (D0000 H) +
    (2)*z^7*T (D0001 H) +
    (1)*z^6*T (D0011 H) +
    (12)*z^5*T (D0003 H) +
    (24)*z^4*T (D0013 H) +
    (12)*z^3*T (D0113 H) +
    (36)*z^2*T (D0033 H) := by
  rw [expand022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
  all_goals ring1

theorem expand0001 (hi : Raw.index H≤6) :
    (D0001 (T H)) =
    (1)*z^5*T (D0000 H) +
    (3)*z^4*T (D0001 H) +
    (3)*z^3*T (D0011 H) +
    (1)*z^2*T (D0111 H) +
    (-2)*z^3*T (D0002 H) +
    (-6)*z^2*T (D0012 H) +
    (-6)*z^1*T (D0112 H) +
    (-2)*T (D1112 H) := by
  rw [expand001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0013 (hi : Raw.index H≤6) :
    (D0013 (T H)) =
    (1)*z^8*T (D0000 H) +
    (2)*z^7*T (D0001 H) +
    (1)*z^6*T (D0011 H) +
    (-2)*z^6*T (D0002 H) +
    (-4)*z^5*T (D0012 H) +
    (-2)*z^4*T (D0112 H) := by
  rw [expand013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0012 (hi : Raw.index H≤6) :
    (D0012 (T H)) =
    (1)*z^7*T (D0000 H) +
    (2)*z^6*T (D0001 H) +
    (1)*z^5*T (D0011 H) +
    (-2)*z^5*T (D0002 H) +
    (-4)*z^4*T (D0012 H) +
    (-2)*z^3*T (D0112 H) +
    (6)*z^4*T (D0003 H) +
    (12)*z^3*T (D0013 H) +
    (6)*z^2*T (D0113 H) +
    (-12)*z^2*T (D0023 H) +
    (-24)*z^1*T (D0123 H) := by
  rw [expand012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

theorem expand0122 (hi : Raw.index H≤6) :
    (D0122 (T H)) =
    (1)*z^9*T (D0000 H) +
    (1)*z^8*T (D0001 H) +
    (-2)*z^7*T (D0002 H) +
    (-2)*z^6*T (D0012 H) +
    (12)*z^6*T (D0003 H) +
    (12)*z^5*T (D0013 H) +
    (-24)*z^4*T (D0023 H) +
    (-24)*z^3*T (D0123 H) +
    (36)*z^3*T (D0033 H) := by
  rw [expand122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
  all_goals ring1

theorem expand0011 (hi : Raw.index H≤6) :
    (D0011 (T H)) =
    (1)*z^6*T (D0000 H) +
    (2)*z^5*T (D0001 H) +
    (1)*z^4*T (D0011 H) +
    (-4)*z^4*T (D0002 H) +
    (-8)*z^3*T (D0012 H) +
    (-4)*z^2*T (D0112 H) +
    (4)*z^2*T (D0022 H) +
    (8)*z^1*T (D0122 H) +
    (4)*T (D1122 H) := by
  rw [expand011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0113 (hi : Raw.index H≤6) :
    (D0113 (T H)) =
    (1)*z^9*T (D0000 H) +
    (1)*z^8*T (D0001 H) +
    (-4)*z^7*T (D0002 H) +
    (-4)*z^6*T (D0012 H) +
    (4)*z^5*T (D0022 H) +
    (4)*z^4*T (D0122 H) := by
  rw [expand113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0112 (hi : Raw.index H≤6) :
    (D0112 (T H)) =
    (1)*z^8*T (D0000 H) +
    (1)*z^7*T (D0001 H) +
    (-4)*z^6*T (D0002 H) +
    (-4)*z^5*T (D0012 H) +
    (4)*z^4*T (D0022 H) +
    (4)*z^3*T (D0122 H) +
    (6)*z^5*T (D0003 H) +
    (6)*z^4*T (D0013 H) +
    (-24)*z^3*T (D0023 H) +
    (-24)*z^2*T (D0123 H) := by
  rw [expand112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0111 (hi : Raw.index H≤6) :
    (D0111 (T H)) =
    (1)*z^7*T (D0000 H) +
    (1)*z^6*T (D0001 H) +
    (-6)*z^5*T (D0002 H) +
    (-6)*z^4*T (D0012 H) +
    (12)*z^3*T (D0022 H) +
    (12)*z^2*T (D0122 H) +
    (-8)*z^1*T (D0222 H) := by
  rw [expand111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

theorem expand1112 (hi : Raw.index H≤6) :
    (D1112 (T H)) =
    (1)*z^9*T (D0000 H) +
    (-6)*z^7*T (D0002 H) +
    (12)*z^5*T (D0022 H) +
    (-8)*z^3*T (D0222 H) +
    (6)*z^6*T (D0003 H) +
    (-36)*z^4*T (D0023 H) := by
  rw [expand112 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
  all_goals ring1

theorem expand1111 (hi : Raw.index H≤6) :
    (D1111 (T H)) =
    (1)*z^8*T (D0000 H) +
    (-8)*z^6*T (D0002 H) +
    (24)*z^4*T (D0022 H) +
    (-32)*z^2*T (D0222 H) := by
  rw [expand111 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

theorem expand00000 (hi : Raw.index H≤6) :
    (D00000 (T H)) =
    (1)*z^5*T (D00000 H) +
    (5)*z^4*T (D00001 H) +
    (10)*z^3*T (D00011 H) +
    (10)*z^2*T (D00111 H) +
    (5)*z^1*T (D01111 H) +
    (1)*T (D11111 H) := by
  rw [expand0000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00003 (hi : Raw.index H≤6) :
    (D00003 (T H)) =
    (1)*z^8*T (D00000 H) +
    (4)*z^7*T (D00001 H) +
    (6)*z^6*T (D00011 H) +
    (4)*z^5*T (D00111 H) +
    (1)*z^4*T (D01111 H) := by
  rw [expand0003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00002 (hi : Raw.index H≤6) :
    (D00002 (T H)) =
    (1)*z^7*T (D00000 H) +
    (4)*z^6*T (D00001 H) +
    (6)*z^5*T (D00011 H) +
    (4)*z^4*T (D00111 H) +
    (1)*z^3*T (D01111 H) +
    (6)*z^4*T (D00003 H) +
    (24)*z^3*T (D00013 H) +
    (36)*z^2*T (D00113 H) +
    (24)*z^1*T (D01113 H) := by
  rw [expand0002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

theorem expand00023 (hi : Raw.index H≤6) :
    (D00023 (T H)) =
    (1)*z^10*T (D00000 H) +
    (3)*z^9*T (D00001 H) +
    (3)*z^8*T (D00011 H) +
    (1)*z^7*T (D00111 H) +
    (6)*z^7*T (D00003 H) +
    (18)*z^6*T (D00013 H) +
    (18)*z^5*T (D00113 H) +
    (6)*z^4*T (D01113 H) := by
  rw [expand0023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00022 (hi : Raw.index H≤6) :
    (D00022 (T H)) =
    (1)*z^9*T (D00000 H) +
    (3)*z^8*T (D00001 H) +
    (3)*z^7*T (D00011 H) +
    (1)*z^6*T (D00111 H) +
    (12)*z^6*T (D00003 H) +
    (36)*z^5*T (D00013 H) +
    (36)*z^4*T (D00113 H) +
    (12)*z^3*T (D01113 H) +
    (36)*z^3*T (D00033 H) := by
  rw [expand0022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
  all_goals ring1

theorem expand00001 (hi : Raw.index H≤6) :
    (D00001 (T H)) =
    (1)*z^6*T (D00000 H) +
    (4)*z^5*T (D00001 H) +
    (6)*z^4*T (D00011 H) +
    (4)*z^3*T (D00111 H) +
    (1)*z^2*T (D01111 H) +
    (-2)*z^4*T (D00002 H) +
    (-8)*z^3*T (D00012 H) +
    (-12)*z^2*T (D00112 H) +
    (-8)*z^1*T (D01112 H) +
    (-2)*T (D11112 H) := by
  rw [expand0001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00013 (hi : Raw.index H≤6) :
    (D00013 (T H)) =
    (1)*z^9*T (D00000 H) +
    (3)*z^8*T (D00001 H) +
    (3)*z^7*T (D00011 H) +
    (1)*z^6*T (D00111 H) +
    (-2)*z^7*T (D00002 H) +
    (-6)*z^6*T (D00012 H) +
    (-6)*z^5*T (D00112 H) +
    (-2)*z^4*T (D01112 H) := by
  rw [expand0013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00012 (hi : Raw.index H≤6) :
    (D00012 (T H)) =
    (1)*z^8*T (D00000 H) +
    (3)*z^7*T (D00001 H) +
    (3)*z^6*T (D00011 H) +
    (1)*z^5*T (D00111 H) +
    (-2)*z^6*T (D00002 H) +
    (-6)*z^5*T (D00012 H) +
    (-6)*z^4*T (D00112 H) +
    (-2)*z^3*T (D01112 H) +
    (6)*z^5*T (D00003 H) +
    (18)*z^4*T (D00013 H) +
    (18)*z^3*T (D00113 H) +
    (6)*z^2*T (D01113 H) +
    (-12)*z^3*T (D00023 H) +
    (-36)*z^2*T (D00123 H) := by
  rw [expand0012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

theorem expand00122 (hi : Raw.index H≤6) :
    (D00122 (T H)) =
    (1)*z^10*T (D00000 H) +
    (2)*z^9*T (D00001 H) +
    (1)*z^8*T (D00011 H) +
    (-2)*z^8*T (D00002 H) +
    (-4)*z^7*T (D00012 H) +
    (-2)*z^6*T (D00112 H) +
    (12)*z^7*T (D00003 H) +
    (24)*z^6*T (D00013 H) +
    (12)*z^5*T (D00113 H) +
    (-24)*z^5*T (D00023 H) +
    (-48)*z^4*T (D00123 H) +
    (36)*z^4*T (D00033 H) := by
  rw [expand0122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi,die133 hi]
  all_goals ring1

theorem expand00011 (hi : Raw.index H≤6) :
    (D00011 (T H)) =
    (1)*z^7*T (D00000 H) +
    (3)*z^6*T (D00001 H) +
    (3)*z^5*T (D00011 H) +
    (1)*z^4*T (D00111 H) +
    (-4)*z^5*T (D00002 H) +
    (-12)*z^4*T (D00012 H) +
    (-12)*z^3*T (D00112 H) +
    (-4)*z^2*T (D01112 H) +
    (4)*z^3*T (D00022 H) +
    (12)*z^2*T (D00122 H) +
    (12)*z^1*T (D01122 H) := by
  rw [expand0011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

theorem expand00113 (hi : Raw.index H≤6) :
    (D00113 (T H)) =
    (1)*z^10*T (D00000 H) +
    (2)*z^9*T (D00001 H) +
    (1)*z^8*T (D00011 H) +
    (-4)*z^8*T (D00002 H) +
    (-8)*z^7*T (D00012 H) +
    (-4)*z^6*T (D00112 H) +
    (4)*z^6*T (D00022 H) +
    (8)*z^5*T (D00122 H) +
    (4)*z^4*T (D01122 H) := by
  rw [expand0113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand00112 (hi : Raw.index H≤6) :
    (D00112 (T H)) =
    (1)*z^9*T (D00000 H) +
    (2)*z^8*T (D00001 H) +
    (1)*z^7*T (D00011 H) +
    (-4)*z^7*T (D00002 H) +
    (-8)*z^6*T (D00012 H) +
    (-4)*z^5*T (D00112 H) +
    (4)*z^5*T (D00022 H) +
    (8)*z^4*T (D00122 H) +
    (4)*z^3*T (D01122 H) +
    (6)*z^6*T (D00003 H) +
    (12)*z^5*T (D00013 H) +
    (6)*z^4*T (D00113 H) +
    (-24)*z^4*T (D00023 H) +
    (-48)*z^3*T (D00123 H) := by
  rw [expand0112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
  all_goals ring1

theorem expand00111 (hi : Raw.index H≤6) :
    (D00111 (T H)) =
    (1)*z^8*T (D00000 H) +
    (2)*z^7*T (D00001 H) +
    (1)*z^6*T (D00011 H) +
    (-6)*z^6*T (D00002 H) +
    (-12)*z^5*T (D00012 H) +
    (-6)*z^4*T (D00112 H) +
    (12)*z^4*T (D00022 H) +
    (24)*z^3*T (D00122 H) +
    (12)*z^2*T (D01122 H) +
    (-8)*z^2*T (D00222 H) := by
  rw [expand0111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

theorem expand01112 (hi : Raw.index H≤6) :
    (D01112 (T H)) =
    (1)*z^10*T (D00000 H) +
    (1)*z^9*T (D00001 H) +
    (-6)*z^8*T (D00002 H) +
    (-6)*z^7*T (D00012 H) +
    (12)*z^6*T (D00022 H) +
    (12)*z^5*T (D00122 H) +
    (-8)*z^4*T (D00222 H) +
    (6)*z^7*T (D00003 H) +
    (6)*z^6*T (D00013 H) +
    (-36)*z^5*T (D00023 H) +
    (-36)*z^4*T (D00123 H) := by
  rw [expand1112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

theorem expand01111 (hi : Raw.index H≤6) :
    (D01111 (T H)) =
    (1)*z^9*T (D00000 H) +
    (1)*z^8*T (D00001 H) +
    (-8)*z^7*T (D00002 H) +
    (-8)*z^6*T (D00012 H) +
    (24)*z^5*T (D00022 H) +
    (24)*z^4*T (D00122 H) +
    (-32)*z^3*T (D00222 H) := by
  rw [expand1111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

theorem expand11111 (hi : Raw.index H≤6) :
    (D11111 (T H)) =
    (1)*z^10*T (D00000 H) +
    (-10)*z^8*T (D00002 H) +
    (40)*z^6*T (D00022 H) +
    (-80)*z^4*T (D00222 H) := by
  rw [expand1111 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
  all_goals ring1

theorem expand000000 (hi : Raw.index H≤6) :
    (D000000 (T H)) =
    (1)*z^6*T (D000000 H) +
    (6)*z^5*T (D000001 H) +
    (15)*z^4*T (D000011 H) +
    (20)*z^3*T (D000111 H) +
    (15)*z^2*T (D001111 H) +
    (6)*z^1*T (D011111 H) +
    (1)*T (D111111 H) := by
  rw [expand00000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand000003 (hi : Raw.index H≤6) :
    (D000003 (T H)) =
    (1)*z^9*T (D000000 H) +
    (5)*z^8*T (D000001 H) +
    (10)*z^7*T (D000011 H) +
    (10)*z^6*T (D000111 H) +
    (5)*z^5*T (D001111 H) +
    (1)*z^4*T (D011111 H) := by
  rw [expand00003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand000002 (hi : Raw.index H≤6) :
    (D000002 (T H)) =
    (1)*z^8*T (D000000 H) +
    (5)*z^7*T (D000001 H) +
    (10)*z^6*T (D000011 H) +
    (10)*z^5*T (D000111 H) +
    (5)*z^4*T (D001111 H) +
    (1)*z^3*T (D011111 H) +
    (6)*z^5*T (D000003 H) +
    (30)*z^4*T (D000013 H) +
    (60)*z^3*T (D000113 H) +
    (60)*z^2*T (D001113 H) := by
  rw [expand00002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

theorem expand000022 (hi : Raw.index H≤6) :
    (D000022 (T H)) =
    (1)*z^10*T (D000000 H) +
    (4)*z^9*T (D000001 H) +
    (6)*z^8*T (D000011 H) +
    (4)*z^7*T (D000111 H) +
    (1)*z^6*T (D001111 H) +
    (12)*z^7*T (D000003 H) +
    (48)*z^6*T (D000013 H) +
    (72)*z^5*T (D000113 H) +
    (48)*z^4*T (D001113 H) +
    (36)*z^4*T (D000033 H) := by
  rw [expand00022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
  all_goals ring1

theorem expand000001 (hi : Raw.index H≤6) :
    (D000001 (T H)) =
    (1)*z^7*T (D000000 H) +
    (5)*z^6*T (D000001 H) +
    (10)*z^5*T (D000011 H) +
    (10)*z^4*T (D000111 H) +
    (5)*z^3*T (D001111 H) +
    (1)*z^2*T (D011111 H) +
    (-2)*z^5*T (D000002 H) +
    (-10)*z^4*T (D000012 H) +
    (-20)*z^3*T (D000112 H) +
    (-20)*z^2*T (D001112 H) +
    (-10)*z^1*T (D011112 H) := by
  rw [expand00001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

theorem expand000013 (hi : Raw.index H≤6) :
    (D000013 (T H)) =
    (1)*z^10*T (D000000 H) +
    (4)*z^9*T (D000001 H) +
    (6)*z^8*T (D000011 H) +
    (4)*z^7*T (D000111 H) +
    (1)*z^6*T (D001111 H) +
    (-2)*z^8*T (D000002 H) +
    (-8)*z^7*T (D000012 H) +
    (-12)*z^6*T (D000112 H) +
    (-8)*z^5*T (D001112 H) +
    (-2)*z^4*T (D011112 H) := by
  rw [expand00013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand000012 (hi : Raw.index H≤6) :
    (D000012 (T H)) =
    (1)*z^9*T (D000000 H) +
    (4)*z^8*T (D000001 H) +
    (6)*z^7*T (D000011 H) +
    (4)*z^6*T (D000111 H) +
    (1)*z^5*T (D001111 H) +
    (-2)*z^7*T (D000002 H) +
    (-8)*z^6*T (D000012 H) +
    (-12)*z^5*T (D000112 H) +
    (-8)*z^4*T (D001112 H) +
    (-2)*z^3*T (D011112 H) +
    (6)*z^6*T (D000003 H) +
    (24)*z^5*T (D000013 H) +
    (36)*z^4*T (D000113 H) +
    (24)*z^3*T (D001113 H) +
    (-12)*z^4*T (D000023 H) +
    (-48)*z^3*T (D000123 H) := by
  rw [expand00012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
  all_goals ring1

theorem expand000011 (hi : Raw.index H≤6) :
    (D000011 (T H)) =
    (1)*z^8*T (D000000 H) +
    (4)*z^7*T (D000001 H) +
    (6)*z^6*T (D000011 H) +
    (4)*z^5*T (D000111 H) +
    (1)*z^4*T (D001111 H) +
    (-4)*z^6*T (D000002 H) +
    (-16)*z^5*T (D000012 H) +
    (-24)*z^4*T (D000112 H) +
    (-16)*z^3*T (D001112 H) +
    (-4)*z^2*T (D011112 H) +
    (4)*z^4*T (D000022 H) +
    (16)*z^3*T (D000122 H) +
    (24)*z^2*T (D001122 H) := by
  rw [expand00011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
  all_goals ring1

theorem expand000112 (hi : Raw.index H≤6) :
    (D000112 (T H)) =
    (1)*z^10*T (D000000 H) +
    (3)*z^9*T (D000001 H) +
    (3)*z^8*T (D000011 H) +
    (1)*z^7*T (D000111 H) +
    (-4)*z^8*T (D000002 H) +
    (-12)*z^7*T (D000012 H) +
    (-12)*z^6*T (D000112 H) +
    (-4)*z^5*T (D001112 H) +
    (4)*z^6*T (D000022 H) +
    (12)*z^5*T (D000122 H) +
    (12)*z^4*T (D001122 H) +
    (6)*z^7*T (D000003 H) +
    (18)*z^6*T (D000013 H) +
    (18)*z^5*T (D000113 H) +
    (6)*z^4*T (D001113 H) +
    (-24)*z^5*T (D000023 H) +
    (-72)*z^4*T (D000123 H) := by
  rw [expand00112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1123 hi]
  all_goals ring1

theorem expand000111 (hi : Raw.index H≤6) :
    (D000111 (T H)) =
    (1)*z^9*T (D000000 H) +
    (3)*z^8*T (D000001 H) +
    (3)*z^7*T (D000011 H) +
    (1)*z^6*T (D000111 H) +
    (-6)*z^7*T (D000002 H) +
    (-18)*z^6*T (D000012 H) +
    (-18)*z^5*T (D000112 H) +
    (-6)*z^4*T (D001112 H) +
    (12)*z^5*T (D000022 H) +
    (36)*z^4*T (D000122 H) +
    (36)*z^3*T (D001122 H) +
    (-8)*z^3*T (D000222 H) := by
  rw [expand00111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand001111 (hi : Raw.index H≤6) :
    (D001111 (T H)) =
    (1)*z^10*T (D000000 H) +
    (2)*z^9*T (D000001 H) +
    (1)*z^8*T (D000011 H) +
    (-8)*z^8*T (D000002 H) +
    (-16)*z^7*T (D000012 H) +
    (-8)*z^6*T (D000112 H) +
    (24)*z^6*T (D000022 H) +
    (48)*z^5*T (D000122 H) +
    (24)*z^4*T (D001122 H) +
    (-32)*z^4*T (D000222 H) := by
  rw [expand01111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
  all_goals ring1

theorem expand0000000 (hi : Raw.index H≤6) :
    (D0000000 (T H)) =
    (1)*z^7*T (D0000000 H) +
    (7)*z^6*T (D0000001 H) +
    (21)*z^5*T (D0000011 H) +
    (35)*z^4*T (D0000111 H) +
    (35)*z^3*T (D0001111 H) +
    (21)*z^2*T (D0011111 H) +
    (7)*z^1*T (D0111111 H) := by
  rw [expand000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand0000003 (hi : Raw.index H≤6) :
    (D0000003 (T H)) =
    (1)*z^10*T (D0000000 H) +
    (6)*z^9*T (D0000001 H) +
    (15)*z^8*T (D0000011 H) +
    (20)*z^7*T (D0000111 H) +
    (15)*z^6*T (D0001111 H) +
    (6)*z^5*T (D0011111 H) +
    (1)*z^4*T (D0111111 H) := by
  rw [expand000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
  all_goals ring1

theorem expand0000002 (hi : Raw.index H≤6) :
    (D0000002 (T H)) =
    (1)*z^9*T (D0000000 H) +
    (6)*z^8*T (D0000001 H) +
    (15)*z^7*T (D0000011 H) +
    (20)*z^6*T (D0000111 H) +
    (15)*z^5*T (D0001111 H) +
    (6)*z^4*T (D0011111 H) +
    (1)*z^3*T (D0111111 H) +
    (6)*z^6*T (D0000003 H) +
    (36)*z^5*T (D0000013 H) +
    (90)*z^4*T (D0000113 H) +
    (120)*z^3*T (D0001113 H) := by
  rw [expand000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
  all_goals ring1

theorem expand0000022 (hi : Raw.index H≤6) :
    (D0000022 (T H)) =
    (1)*z^11*T (D0000000 H) +
    (5)*z^10*T (D0000001 H) +
    (10)*z^9*T (D0000011 H) +
    (10)*z^8*T (D0000111 H) +
    (5)*z^7*T (D0001111 H) +
    (1)*z^6*T (D0011111 H) +
    (12)*z^8*T (D0000003 H) +
    (60)*z^7*T (D0000013 H) +
    (120)*z^6*T (D0000113 H) +
    (120)*z^5*T (D0001113 H) +
    (36)*z^5*T (D0000033 H) := by
  rw [expand000022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
  all_goals ring1

theorem expand0000001 (hi : Raw.index H≤6) :
    (D0000001 (T H)) =
    (1)*z^8*T (D0000000 H) +
    (6)*z^7*T (D0000001 H) +
    (15)*z^6*T (D0000011 H) +
    (20)*z^5*T (D0000111 H) +
    (15)*z^4*T (D0001111 H) +
    (6)*z^3*T (D0011111 H) +
    (1)*z^2*T (D0111111 H) +
    (-2)*z^6*T (D0000002 H) +
    (-12)*z^5*T (D0000012 H) +
    (-30)*z^4*T (D0000112 H) +
    (-40)*z^3*T (D0001112 H) +
    (-30)*z^2*T (D0011112 H) := by
  rw [expand000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

theorem expand0000013 (hi : Raw.index H≤6) :
    (D0000013 (T H)) =
    (1)*z^11*T (D0000000 H) +
    (5)*z^10*T (D0000001 H) +
    (10)*z^9*T (D0000011 H) +
    (10)*z^8*T (D0000111 H) +
    (5)*z^7*T (D0001111 H) +
    (1)*z^6*T (D0011111 H) +
    (-2)*z^9*T (D0000002 H) +
    (-10)*z^8*T (D0000012 H) +
    (-20)*z^7*T (D0000112 H) +
    (-20)*z^6*T (D0001112 H) +
    (-10)*z^5*T (D0011112 H) := by
  rw [expand000013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

theorem expand0000012 (hi : Raw.index H≤6) :
    (D0000012 (T H)) =
    (1)*z^10*T (D0000000 H) +
    (5)*z^9*T (D0000001 H) +
    (10)*z^8*T (D0000011 H) +
    (10)*z^7*T (D0000111 H) +
    (5)*z^6*T (D0001111 H) +
    (1)*z^5*T (D0011111 H) +
    (-2)*z^8*T (D0000002 H) +
    (-10)*z^7*T (D0000012 H) +
    (-20)*z^6*T (D0000112 H) +
    (-20)*z^5*T (D0001112 H) +
    (-10)*z^4*T (D0011112 H) +
    (6)*z^7*T (D0000003 H) +
    (30)*z^6*T (D0000013 H) +
    (60)*z^5*T (D0000113 H) +
    (60)*z^4*T (D0001113 H) +
    (-12)*z^5*T (D0000023 H) +
    (-60)*z^4*T (D0000123 H) := by
  rw [expand000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

theorem expand0000011 (hi : Raw.index H≤6) :
    (D0000011 (T H)) =
    (1)*z^9*T (D0000000 H) +
    (5)*z^8*T (D0000001 H) +
    (10)*z^7*T (D0000011 H) +
    (10)*z^6*T (D0000111 H) +
    (5)*z^5*T (D0001111 H) +
    (1)*z^4*T (D0011111 H) +
    (-4)*z^7*T (D0000002 H) +
    (-20)*z^6*T (D0000012 H) +
    (-40)*z^5*T (D0000112 H) +
    (-40)*z^4*T (D0001112 H) +
    (-20)*z^3*T (D0011112 H) +
    (4)*z^5*T (D0000022 H) +
    (20)*z^4*T (D0000122 H) +
    (40)*z^3*T (D0001122 H) := by
  rw [expand000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
  all_goals ring1

theorem expand0000112 (hi : Raw.index H≤6) :
    (D0000112 (T H)) =
    (1)*z^11*T (D0000000 H) +
    (4)*z^10*T (D0000001 H) +
    (6)*z^9*T (D0000011 H) +
    (4)*z^8*T (D0000111 H) +
    (1)*z^7*T (D0001111 H) +
    (-4)*z^9*T (D0000002 H) +
    (-16)*z^8*T (D0000012 H) +
    (-24)*z^7*T (D0000112 H) +
    (-16)*z^6*T (D0001112 H) +
    (-4)*z^5*T (D0011112 H) +
    (4)*z^7*T (D0000022 H) +
    (16)*z^6*T (D0000122 H) +
    (24)*z^5*T (D0001122 H) +
    (6)*z^8*T (D0000003 H) +
    (24)*z^7*T (D0000013 H) +
    (36)*z^6*T (D0000113 H) +
    (24)*z^5*T (D0001113 H) +
    (-24)*z^6*T (D0000023 H) +
    (-96)*z^5*T (D0000123 H) := by
  rw [expand000112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

theorem expand0000111 (hi : Raw.index H≤6) :
    (D0000111 (T H)) =
    (1)*z^10*T (D0000000 H) +
    (4)*z^9*T (D0000001 H) +
    (6)*z^8*T (D0000011 H) +
    (4)*z^7*T (D0000111 H) +
    (1)*z^6*T (D0001111 H) +
    (-6)*z^8*T (D0000002 H) +
    (-24)*z^7*T (D0000012 H) +
    (-36)*z^6*T (D0000112 H) +
    (-24)*z^5*T (D0001112 H) +
    (-6)*z^4*T (D0011112 H) +
    (12)*z^6*T (D0000022 H) +
    (48)*z^5*T (D0000122 H) +
    (72)*z^4*T (D0001122 H) +
    (-8)*z^4*T (D0000222 H) := by
  rw [expand000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand0001111 (hi : Raw.index H≤6) :
    (D0001111 (T H)) =
    (1)*z^11*T (D0000000 H) +
    (3)*z^10*T (D0000001 H) +
    (3)*z^9*T (D0000011 H) +
    (1)*z^8*T (D0000111 H) +
    (-8)*z^9*T (D0000002 H) +
    (-24)*z^8*T (D0000012 H) +
    (-24)*z^7*T (D0000112 H) +
    (-8)*z^6*T (D0001112 H) +
    (24)*z^7*T (D0000022 H) +
    (72)*z^6*T (D0000122 H) +
    (72)*z^5*T (D0001122 H) +
    (-32)*z^5*T (D0000222 H) := by
  rw [expand001111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand00000000 (hi : Raw.index H≤6) :
    (D00000000 (T H)) =
    (1)*z^8*T (D00000000 H) +
    (8)*z^7*T (D00000001 H) +
    (28)*z^6*T (D00000011 H) +
    (56)*z^5*T (D00000111 H) +
    (70)*z^4*T (D00001111 H) +
    (56)*z^3*T (D00011111 H) +
    (28)*z^2*T (D00111111 H) := by
  rw [expand0000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand00000003 (hi : Raw.index H≤6) :
    (D00000003 (T H)) =
    (1)*z^11*T (D00000000 H) +
    (7)*z^10*T (D00000001 H) +
    (21)*z^9*T (D00000011 H) +
    (35)*z^8*T (D00000111 H) +
    (35)*z^7*T (D00001111 H) +
    (21)*z^6*T (D00011111 H) +
    (7)*z^5*T (D00111111 H) := by
  rw [expand0000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand00000002 (hi : Raw.index H≤6) :
    (D00000002 (T H)) =
    (1)*z^10*T (D00000000 H) +
    (7)*z^9*T (D00000001 H) +
    (21)*z^8*T (D00000011 H) +
    (35)*z^7*T (D00000111 H) +
    (35)*z^6*T (D00001111 H) +
    (21)*z^5*T (D00011111 H) +
    (7)*z^4*T (D00111111 H) +
    (6)*z^7*T (D00000003 H) +
    (42)*z^6*T (D00000013 H) +
    (126)*z^5*T (D00000113 H) +
    (210)*z^4*T (D00001113 H) := by
  rw [expand0000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

theorem expand00000022 (hi : Raw.index H≤6) :
    (D00000022 (T H)) =
    (1)*z^12*T (D00000000 H) +
    (6)*z^11*T (D00000001 H) +
    (15)*z^10*T (D00000011 H) +
    (20)*z^9*T (D00000111 H) +
    (15)*z^8*T (D00001111 H) +
    (6)*z^7*T (D00011111 H) +
    (1)*z^6*T (D00111111 H) +
    (12)*z^9*T (D00000003 H) +
    (72)*z^8*T (D00000013 H) +
    (180)*z^7*T (D00000113 H) +
    (240)*z^6*T (D00001113 H) +
    (36)*z^6*T (D00000033 H) := by
  rw [expand0000022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
  all_goals ring1

theorem expand00000001 (hi : Raw.index H≤6) :
    (D00000001 (T H)) =
    (1)*z^9*T (D00000000 H) +
    (7)*z^8*T (D00000001 H) +
    (21)*z^7*T (D00000011 H) +
    (35)*z^6*T (D00000111 H) +
    (35)*z^5*T (D00001111 H) +
    (21)*z^4*T (D00011111 H) +
    (7)*z^3*T (D00111111 H) +
    (-2)*z^7*T (D00000002 H) +
    (-14)*z^6*T (D00000012 H) +
    (-42)*z^5*T (D00000112 H) +
    (-70)*z^4*T (D00001112 H) +
    (-70)*z^3*T (D00011112 H) := by
  rw [expand0000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

theorem expand00000013 (hi : Raw.index H≤6) :
    (D00000013 (T H)) =
    (1)*z^12*T (D00000000 H) +
    (6)*z^11*T (D00000001 H) +
    (15)*z^10*T (D00000011 H) +
    (20)*z^9*T (D00000111 H) +
    (15)*z^8*T (D00001111 H) +
    (6)*z^7*T (D00011111 H) +
    (1)*z^6*T (D00111111 H) +
    (-2)*z^10*T (D00000002 H) +
    (-12)*z^9*T (D00000012 H) +
    (-30)*z^8*T (D00000112 H) +
    (-40)*z^7*T (D00001112 H) +
    (-30)*z^6*T (D00011112 H) := by
  rw [expand0000013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
  all_goals ring1

theorem expand00000012 (hi : Raw.index H≤6) :
    (D00000012 (T H)) =
    (1)*z^11*T (D00000000 H) +
    (6)*z^10*T (D00000001 H) +
    (15)*z^9*T (D00000011 H) +
    (20)*z^8*T (D00000111 H) +
    (15)*z^7*T (D00001111 H) +
    (6)*z^6*T (D00011111 H) +
    (1)*z^5*T (D00111111 H) +
    (-2)*z^9*T (D00000002 H) +
    (-12)*z^8*T (D00000012 H) +
    (-30)*z^7*T (D00000112 H) +
    (-40)*z^6*T (D00001112 H) +
    (-30)*z^5*T (D00011112 H) +
    (6)*z^8*T (D00000003 H) +
    (36)*z^7*T (D00000013 H) +
    (90)*z^6*T (D00000113 H) +
    (120)*z^5*T (D00001113 H) +
    (-12)*z^6*T (D00000023 H) +
    (-72)*z^5*T (D00000123 H) := by
  rw [expand0000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

theorem expand00000011 (hi : Raw.index H≤6) :
    (D00000011 (T H)) =
    (1)*z^10*T (D00000000 H) +
    (6)*z^9*T (D00000001 H) +
    (15)*z^8*T (D00000011 H) +
    (20)*z^7*T (D00000111 H) +
    (15)*z^6*T (D00001111 H) +
    (6)*z^5*T (D00011111 H) +
    (1)*z^4*T (D00111111 H) +
    (-4)*z^8*T (D00000002 H) +
    (-24)*z^7*T (D00000012 H) +
    (-60)*z^6*T (D00000112 H) +
    (-80)*z^5*T (D00001112 H) +
    (-60)*z^4*T (D00011112 H) +
    (4)*z^6*T (D00000022 H) +
    (24)*z^5*T (D00000122 H) +
    (60)*z^4*T (D00001122 H) := by
  rw [expand0000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
  all_goals ring1

theorem expand00000112 (hi : Raw.index H≤6) :
    (D00000112 (T H)) =
    (1)*z^12*T (D00000000 H) +
    (5)*z^11*T (D00000001 H) +
    (10)*z^10*T (D00000011 H) +
    (10)*z^9*T (D00000111 H) +
    (5)*z^8*T (D00001111 H) +
    (1)*z^7*T (D00011111 H) +
    (-4)*z^10*T (D00000002 H) +
    (-20)*z^9*T (D00000012 H) +
    (-40)*z^8*T (D00000112 H) +
    (-40)*z^7*T (D00001112 H) +
    (-20)*z^6*T (D00011112 H) +
    (4)*z^8*T (D00000022 H) +
    (20)*z^7*T (D00000122 H) +
    (40)*z^6*T (D00001122 H) +
    (6)*z^9*T (D00000003 H) +
    (30)*z^8*T (D00000013 H) +
    (60)*z^7*T (D00000113 H) +
    (60)*z^6*T (D00001113 H) +
    (-24)*z^7*T (D00000023 H) +
    (-120)*z^6*T (D00000123 H) := by
  rw [expand0000112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

theorem expand00000111 (hi : Raw.index H≤6) :
    (D00000111 (T H)) =
    (1)*z^11*T (D00000000 H) +
    (5)*z^10*T (D00000001 H) +
    (10)*z^9*T (D00000011 H) +
    (10)*z^8*T (D00000111 H) +
    (5)*z^7*T (D00001111 H) +
    (1)*z^6*T (D00011111 H) +
    (-6)*z^9*T (D00000002 H) +
    (-30)*z^8*T (D00000012 H) +
    (-60)*z^7*T (D00000112 H) +
    (-60)*z^6*T (D00001112 H) +
    (-30)*z^5*T (D00011112 H) +
    (12)*z^7*T (D00000022 H) +
    (60)*z^6*T (D00000122 H) +
    (120)*z^5*T (D00001122 H) +
    (-8)*z^5*T (D00000222 H) := by
  rw [expand0000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand00001111 (hi : Raw.index H≤6) :
    (D00001111 (T H)) =
    (1)*z^12*T (D00000000 H) +
    (4)*z^11*T (D00000001 H) +
    (6)*z^10*T (D00000011 H) +
    (4)*z^9*T (D00000111 H) +
    (1)*z^8*T (D00001111 H) +
    (-8)*z^10*T (D00000002 H) +
    (-32)*z^9*T (D00000012 H) +
    (-48)*z^8*T (D00000112 H) +
    (-32)*z^7*T (D00001112 H) +
    (-8)*z^6*T (D00011112 H) +
    (24)*z^8*T (D00000022 H) +
    (96)*z^7*T (D00000122 H) +
    (144)*z^6*T (D00001122 H) +
    (-32)*z^6*T (D00000222 H) := by
  rw [expand0001111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand000000000 (hi : Raw.index H≤6) :
    (D000000000 (T H)) =
    (1)*z^9*T (D000000000 H) +
    (9)*z^8*T (D000000001 H) +
    (36)*z^7*T (D000000011 H) +
    (84)*z^6*T (D000000111 H) +
    (126)*z^5*T (D000001111 H) +
    (126)*z^4*T (D000011111 H) +
    (84)*z^3*T (D000111111 H) := by
  rw [expand00000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand000000003 (hi : Raw.index H≤6) :
    (D000000003 (T H)) =
    (1)*z^12*T (D000000000 H) +
    (8)*z^11*T (D000000001 H) +
    (28)*z^10*T (D000000011 H) +
    (56)*z^9*T (D000000111 H) +
    (70)*z^8*T (D000001111 H) +
    (56)*z^7*T (D000011111 H) +
    (28)*z^6*T (D000111111 H) := by
  rw [expand00000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand000000002 (hi : Raw.index H≤6) :
    (D000000002 (T H)) =
    (1)*z^11*T (D000000000 H) +
    (8)*z^10*T (D000000001 H) +
    (28)*z^9*T (D000000011 H) +
    (56)*z^8*T (D000000111 H) +
    (70)*z^7*T (D000001111 H) +
    (56)*z^6*T (D000011111 H) +
    (28)*z^5*T (D000111111 H) +
    (6)*z^8*T (D000000003 H) +
    (48)*z^7*T (D000000013 H) +
    (168)*z^6*T (D000000113 H) +
    (336)*z^5*T (D000001113 H) := by
  rw [expand00000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

theorem expand000000022 (hi : Raw.index H≤6) :
    (D000000022 (T H)) =
    (1)*z^13*T (D000000000 H) +
    (7)*z^12*T (D000000001 H) +
    (21)*z^11*T (D000000011 H) +
    (35)*z^10*T (D000000111 H) +
    (35)*z^9*T (D000001111 H) +
    (21)*z^8*T (D000011111 H) +
    (7)*z^7*T (D000111111 H) +
    (12)*z^10*T (D000000003 H) +
    (84)*z^9*T (D000000013 H) +
    (252)*z^8*T (D000000113 H) +
    (420)*z^7*T (D000001113 H) +
    (36)*z^7*T (D000000033 H) := by
  rw [expand00000022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi,die133 hi]
  all_goals ring1

theorem expand000000001 (hi : Raw.index H≤6) :
    (D000000001 (T H)) =
    (1)*z^10*T (D000000000 H) +
    (8)*z^9*T (D000000001 H) +
    (28)*z^8*T (D000000011 H) +
    (56)*z^7*T (D000000111 H) +
    (70)*z^6*T (D000001111 H) +
    (56)*z^5*T (D000011111 H) +
    (28)*z^4*T (D000111111 H) +
    (-2)*z^8*T (D000000002 H) +
    (-16)*z^7*T (D000000012 H) +
    (-56)*z^6*T (D000000112 H) +
    (-112)*z^5*T (D000001112 H) +
    (-140)*z^4*T (D000011112 H) := by
  rw [expand00000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

theorem expand000000013 (hi : Raw.index H≤6) :
    (D000000013 (T H)) =
    (1)*z^13*T (D000000000 H) +
    (7)*z^12*T (D000000001 H) +
    (21)*z^11*T (D000000011 H) +
    (35)*z^10*T (D000000111 H) +
    (35)*z^9*T (D000001111 H) +
    (21)*z^8*T (D000011111 H) +
    (7)*z^7*T (D000111111 H) +
    (-2)*z^11*T (D000000002 H) +
    (-14)*z^10*T (D000000012 H) +
    (-42)*z^9*T (D000000112 H) +
    (-70)*z^8*T (D000001112 H) +
    (-70)*z^7*T (D000011112 H) := by
  rw [expand00000013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

theorem expand000000012 (hi : Raw.index H≤6) :
    (D000000012 (T H)) =
    (1)*z^12*T (D000000000 H) +
    (7)*z^11*T (D000000001 H) +
    (21)*z^10*T (D000000011 H) +
    (35)*z^9*T (D000000111 H) +
    (35)*z^8*T (D000001111 H) +
    (21)*z^7*T (D000011111 H) +
    (7)*z^6*T (D000111111 H) +
    (-2)*z^10*T (D000000002 H) +
    (-14)*z^9*T (D000000012 H) +
    (-42)*z^8*T (D000000112 H) +
    (-70)*z^7*T (D000001112 H) +
    (-70)*z^6*T (D000011112 H) +
    (6)*z^9*T (D000000003 H) +
    (42)*z^8*T (D000000013 H) +
    (126)*z^7*T (D000000113 H) +
    (210)*z^6*T (D000001113 H) +
    (-12)*z^7*T (D000000023 H) +
    (-84)*z^6*T (D000000123 H) := by
  rw [expand00000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

theorem expand000000011 (hi : Raw.index H≤6) :
    (D000000011 (T H)) =
    (1)*z^11*T (D000000000 H) +
    (7)*z^10*T (D000000001 H) +
    (21)*z^9*T (D000000011 H) +
    (35)*z^8*T (D000000111 H) +
    (35)*z^7*T (D000001111 H) +
    (21)*z^6*T (D000011111 H) +
    (7)*z^5*T (D000111111 H) +
    (-4)*z^9*T (D000000002 H) +
    (-28)*z^8*T (D000000012 H) +
    (-84)*z^7*T (D000000112 H) +
    (-140)*z^6*T (D000001112 H) +
    (-140)*z^5*T (D000011112 H) +
    (4)*z^7*T (D000000022 H) +
    (28)*z^6*T (D000000122 H) +
    (84)*z^5*T (D000001122 H) := by
  rw [expand00000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

theorem expand000000112 (hi : Raw.index H≤6) :
    (D000000112 (T H)) =
    (1)*z^13*T (D000000000 H) +
    (6)*z^12*T (D000000001 H) +
    (15)*z^11*T (D000000011 H) +
    (20)*z^10*T (D000000111 H) +
    (15)*z^9*T (D000001111 H) +
    (6)*z^8*T (D000011111 H) +
    (1)*z^7*T (D000111111 H) +
    (-4)*z^11*T (D000000002 H) +
    (-24)*z^10*T (D000000012 H) +
    (-60)*z^9*T (D000000112 H) +
    (-80)*z^8*T (D000001112 H) +
    (-60)*z^7*T (D000011112 H) +
    (4)*z^9*T (D000000022 H) +
    (24)*z^8*T (D000000122 H) +
    (60)*z^7*T (D000001122 H) +
    (6)*z^10*T (D000000003 H) +
    (36)*z^9*T (D000000013 H) +
    (90)*z^8*T (D000000113 H) +
    (120)*z^7*T (D000001113 H) +
    (-24)*z^8*T (D000000023 H) +
    (-144)*z^7*T (D000000123 H) := by
  rw [expand00000112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

theorem expand000000111 (hi : Raw.index H≤6) :
    (D000000111 (T H)) =
    (1)*z^12*T (D000000000 H) +
    (6)*z^11*T (D000000001 H) +
    (15)*z^10*T (D000000011 H) +
    (20)*z^9*T (D000000111 H) +
    (15)*z^8*T (D000001111 H) +
    (6)*z^7*T (D000011111 H) +
    (1)*z^6*T (D000111111 H) +
    (-6)*z^10*T (D000000002 H) +
    (-36)*z^9*T (D000000012 H) +
    (-90)*z^8*T (D000000112 H) +
    (-120)*z^7*T (D000001112 H) +
    (-90)*z^6*T (D000011112 H) +
    (12)*z^8*T (D000000022 H) +
    (72)*z^7*T (D000000122 H) +
    (180)*z^6*T (D000001122 H) +
    (-8)*z^6*T (D000000222 H) := by
  rw [expand00000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand000001111 (hi : Raw.index H≤6) :
    (D000001111 (T H)) =
    (1)*z^13*T (D000000000 H) +
    (5)*z^12*T (D000000001 H) +
    (10)*z^11*T (D000000011 H) +
    (10)*z^10*T (D000000111 H) +
    (5)*z^9*T (D000001111 H) +
    (1)*z^8*T (D000011111 H) +
    (-8)*z^11*T (D000000002 H) +
    (-40)*z^10*T (D000000012 H) +
    (-80)*z^9*T (D000000112 H) +
    (-80)*z^8*T (D000001112 H) +
    (-40)*z^7*T (D000011112 H) +
    (24)*z^9*T (D000000022 H) +
    (120)*z^8*T (D000000122 H) +
    (240)*z^7*T (D000001122 H) +
    (-32)*z^7*T (D000000222 H) := by
  rw [expand00001111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand0000000000 (hi : Raw.index H≤6) :
    (D0000000000 (T H)) =
    (1)*z^10*T (D0000000000 H) +
    (10)*z^9*T (D0000000001 H) +
    (45)*z^8*T (D0000000011 H) +
    (120)*z^7*T (D0000000111 H) +
    (210)*z^6*T (D0000001111 H) +
    (252)*z^5*T (D0000011111 H) +
    (210)*z^4*T (D0000111111 H) := by
  rw [expand000000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand0000000003 (hi : Raw.index H≤6) :
    (D0000000003 (T H)) =
    (1)*z^13*T (D0000000000 H) +
    (9)*z^12*T (D0000000001 H) +
    (36)*z^11*T (D0000000011 H) +
    (84)*z^10*T (D0000000111 H) +
    (126)*z^9*T (D0000001111 H) +
    (126)*z^8*T (D0000011111 H) +
    (84)*z^7*T (D0000111111 H) := by
  rw [expand000000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
  all_goals ring1

theorem expand0000000002 (hi : Raw.index H≤6) :
    (D0000000002 (T H)) =
    (1)*z^12*T (D0000000000 H) +
    (9)*z^11*T (D0000000001 H) +
    (36)*z^10*T (D0000000011 H) +
    (84)*z^9*T (D0000000111 H) +
    (126)*z^8*T (D0000001111 H) +
    (126)*z^7*T (D0000011111 H) +
    (84)*z^6*T (D0000111111 H) +
    (6)*z^9*T (D0000000003 H) +
    (54)*z^8*T (D0000000013 H) +
    (216)*z^7*T (D0000000113 H) +
    (504)*z^6*T (D0000001113 H) := by
  rw [expand000000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
  all_goals ring1

theorem expand0000000022 (hi : Raw.index H≤6) :
    (D0000000022 (T H)) =
    (1)*z^14*T (D0000000000 H) +
    (8)*z^13*T (D0000000001 H) +
    (28)*z^12*T (D0000000011 H) +
    (56)*z^11*T (D0000000111 H) +
    (70)*z^10*T (D0000001111 H) +
    (56)*z^9*T (D0000011111 H) +
    (28)*z^8*T (D0000111111 H) +
    (12)*z^11*T (D0000000003 H) +
    (96)*z^10*T (D0000000013 H) +
    (336)*z^9*T (D0000000113 H) +
    (672)*z^8*T (D0000001113 H) +
    (36)*z^8*T (D0000000033 H) := by
  rw [expand000000022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi,die133 hi]
  all_goals ring1

theorem expand0000000001 (hi : Raw.index H≤6) :
    (D0000000001 (T H)) =
    (1)*z^11*T (D0000000000 H) +
    (9)*z^10*T (D0000000001 H) +
    (36)*z^9*T (D0000000011 H) +
    (84)*z^8*T (D0000000111 H) +
    (126)*z^7*T (D0000001111 H) +
    (126)*z^6*T (D0000011111 H) +
    (84)*z^5*T (D0000111111 H) +
    (-2)*z^9*T (D0000000002 H) +
    (-18)*z^8*T (D0000000012 H) +
    (-72)*z^7*T (D0000000112 H) +
    (-168)*z^6*T (D0000001112 H) +
    (-252)*z^5*T (D0000011112 H) := by
  rw [expand000000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

theorem expand0000000013 (hi : Raw.index H≤6) :
    (D0000000013 (T H)) =
    (1)*z^14*T (D0000000000 H) +
    (8)*z^13*T (D0000000001 H) +
    (28)*z^12*T (D0000000011 H) +
    (56)*z^11*T (D0000000111 H) +
    (70)*z^10*T (D0000001111 H) +
    (56)*z^9*T (D0000011111 H) +
    (28)*z^8*T (D0000111111 H) +
    (-2)*z^12*T (D0000000002 H) +
    (-16)*z^11*T (D0000000012 H) +
    (-56)*z^10*T (D0000000112 H) +
    (-112)*z^9*T (D0000001112 H) +
    (-140)*z^8*T (D0000011112 H) := by
  rw [expand000000013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
  all_goals ring1

theorem expand0000000012 (hi : Raw.index H≤6) :
    (D0000000012 (T H)) =
    (1)*z^13*T (D0000000000 H) +
    (8)*z^12*T (D0000000001 H) +
    (28)*z^11*T (D0000000011 H) +
    (56)*z^10*T (D0000000111 H) +
    (70)*z^9*T (D0000001111 H) +
    (56)*z^8*T (D0000011111 H) +
    (28)*z^7*T (D0000111111 H) +
    (-2)*z^11*T (D0000000002 H) +
    (-16)*z^10*T (D0000000012 H) +
    (-56)*z^9*T (D0000000112 H) +
    (-112)*z^8*T (D0000001112 H) +
    (-140)*z^7*T (D0000011112 H) +
    (6)*z^10*T (D0000000003 H) +
    (48)*z^9*T (D0000000013 H) +
    (168)*z^8*T (D0000000113 H) +
    (336)*z^7*T (D0000001113 H) +
    (-12)*z^8*T (D0000000023 H) +
    (-96)*z^7*T (D0000000123 H) := by
  rw [expand000000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
  all_goals ring1

theorem expand0000000011 (hi : Raw.index H≤6) :
    (D0000000011 (T H)) =
    (1)*z^12*T (D0000000000 H) +
    (8)*z^11*T (D0000000001 H) +
    (28)*z^10*T (D0000000011 H) +
    (56)*z^9*T (D0000000111 H) +
    (70)*z^8*T (D0000001111 H) +
    (56)*z^7*T (D0000011111 H) +
    (28)*z^6*T (D0000111111 H) +
    (-4)*z^10*T (D0000000002 H) +
    (-32)*z^9*T (D0000000012 H) +
    (-112)*z^8*T (D0000000112 H) +
    (-224)*z^7*T (D0000001112 H) +
    (-280)*z^6*T (D0000011112 H) +
    (4)*z^8*T (D0000000022 H) +
    (32)*z^7*T (D0000000122 H) +
    (112)*z^6*T (D0000001122 H) := by
  rw [expand000000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
  all_goals ring1

theorem expand0000000112 (hi : Raw.index H≤6) :
    (D0000000112 (T H)) =
    (1)*z^14*T (D0000000000 H) +
    (7)*z^13*T (D0000000001 H) +
    (21)*z^12*T (D0000000011 H) +
    (35)*z^11*T (D0000000111 H) +
    (35)*z^10*T (D0000001111 H) +
    (21)*z^9*T (D0000011111 H) +
    (7)*z^8*T (D0000111111 H) +
    (-4)*z^12*T (D0000000002 H) +
    (-28)*z^11*T (D0000000012 H) +
    (-84)*z^10*T (D0000000112 H) +
    (-140)*z^9*T (D0000001112 H) +
    (-140)*z^8*T (D0000011112 H) +
    (4)*z^10*T (D0000000022 H) +
    (28)*z^9*T (D0000000122 H) +
    (84)*z^8*T (D0000001122 H) +
    (6)*z^11*T (D0000000003 H) +
    (42)*z^10*T (D0000000013 H) +
    (126)*z^9*T (D0000000113 H) +
    (210)*z^8*T (D0000001113 H) +
    (-24)*z^9*T (D0000000023 H) +
    (-168)*z^8*T (D0000000123 H) := by
  rw [expand000000112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die11122 hi,die1123 hi]
  all_goals ring1

theorem expand0000000111 (hi : Raw.index H≤6) :
    (D0000000111 (T H)) =
    (1)*z^13*T (D0000000000 H) +
    (7)*z^12*T (D0000000001 H) +
    (21)*z^11*T (D0000000011 H) +
    (35)*z^10*T (D0000000111 H) +
    (35)*z^9*T (D0000001111 H) +
    (21)*z^8*T (D0000011111 H) +
    (7)*z^7*T (D0000111111 H) +
    (-6)*z^11*T (D0000000002 H) +
    (-42)*z^10*T (D0000000012 H) +
    (-126)*z^9*T (D0000000112 H) +
    (-210)*z^8*T (D0000001112 H) +
    (-210)*z^7*T (D0000011112 H) +
    (12)*z^9*T (D0000000022 H) +
    (84)*z^8*T (D0000000122 H) +
    (252)*z^7*T (D0000001122 H) +
    (-8)*z^7*T (D0000000222 H) := by
  rw [expand000000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

theorem expand0000001111 (hi : Raw.index H≤6) :
    (D0000001111 (T H)) =
    (1)*z^14*T (D0000000000 H) +
    (6)*z^13*T (D0000000001 H) +
    (15)*z^12*T (D0000000011 H) +
    (20)*z^11*T (D0000000111 H) +
    (15)*z^10*T (D0000001111 H) +
    (6)*z^9*T (D0000011111 H) +
    (1)*z^8*T (D0000111111 H) +
    (-8)*z^12*T (D0000000002 H) +
    (-48)*z^11*T (D0000000012 H) +
    (-120)*z^10*T (D0000000112 H) +
    (-160)*z^9*T (D0000001112 H) +
    (-120)*z^8*T (D0000011112 H) +
    (24)*z^10*T (D0000000022 H) +
    (144)*z^9*T (D0000000122 H) +
    (360)*z^8*T (D0000001122 H) +
    (-32)*z^8*T (D0000000222 H) := by
  rw [expand000001111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
  all_goals ring1

end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem forced0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((D0000111111 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=42) (by decide) (by decide))
  have eq : (42:Form k) * (z^8 * T ((D0000111111 H))) =
    ((-2)*z^1) * (D0000000003 (T H)) +
    ((1)*z^4) * (D0000000000 (T H)) + z^10 * ((1)*z^4*T (D0000000000 H) +
    (8)*z^3*T (D0000000001 H) +
    (27)*z^2*T (D0000000011 H) +
    (48)*z^1*T (D0000000111 H) +
    (42)*z^0*T (D0000001111 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Ll m 10
theorem forced1 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((D0000011112 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^8 * T ((D0000011112 H))) =
    ((-2)*z^1) * (D0000000003 (T H)) +
    ((2)*z^4) * (D0000000000 (T H)) +
    ((9)*z^0) * (D0000000013 (T H)) +
    ((-6)*z^3) * (D0000000001 (T H)) + z^10 * ((-3)*z^4*T (D0000000000 H) +
    (-20)*z^3*T (D0000000001 H) +
    (-54)*z^2*T (D0000000011 H) +
    (-72)*z^1*T (D0000000111 H) +
    (-42)*z^0*T (D0000001111 H) +
    (6)*z^2*T (D0000000002 H) +
    (36)*z^1*T (D0000000012 H) +
    (72)*z^0*T (D0000000112 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000001 h₀) <+|> Ll m 10
theorem forced2 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((D0000001122 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^8 * T ((D0000001122 H))) =
    ((30)*z^1) * (D0000000003 (T H)) +
    ((19)*z^4) * (D0000000000 (T H)) +
    ((-54)*z^0) * (D0000000013 (T H)) +
    ((-130)*z^3) * (D0000000001 (T H)) +
    ((252)*z^2) * (D0000000011 (T H)) +
    ((-168)*z^1) * (D0000000111 (T H)) +
    ((42)*z^0) * (D0000001111 (T H)) + z^10 * ((9)*z^4*T (D0000000000 H) +
    (50)*z^3*T (D0000000001 H) +
    (99)*z^2*T (D0000000011 H) +
    (72)*z^1*T (D0000000111 H) +
    (-32)*z^2*T (D0000000002 H) +
    (-180)*z^1*T (D0000000012 H) +
    (-288)*z^0*T (D0000000112 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Rr (P0000001111 h₀) <+|> Ll m 10
theorem forced3 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((D0000000222 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=192) (by decide) (by decide))
  have eq : (192:Form k) * (z^8 * T ((D0000000222 H))) =
    ((-12)*z^1) * (D0000000003 (T H)) +
    ((-17)*z^4) * (D0000000000 (T H)) +
    ((18)*z^0) * (D0000000013 (T H)) +
    ((100)*z^3) * (D0000000001 (T H)) +
    ((-189)*z^2) * (D0000000011 (T H)) +
    ((144)*z^1) * (D0000000111 (T H)) +
    ((-42)*z^0) * (D0000001111 (T H)) + z^10 * ((-2)*z^4*T (D0000000000 H) +
    (-10)*z^3*T (D0000000001 H) +
    (-9)*z^2*T (D0000000011 H) +
    (24)*z^1*T (D0000000111 H) +
    (42)*z^0*T (D0000001111 H) +
    (8)*z^2*T (D0000000002 H) +
    (72)*z^1*T (D0000000012 H) +
    (144)*z^0*T (D0000000112 H) +
    (36)*z^0*T (D0000000022 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Rr (P0000001111 h₀) <+|> Ll m 10
theorem forced4 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((7) * (D0000001113 H) + (6) * (D0000000123 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=288) (by decide) (by decide))
  have eq : (288:Form k) * (z^8 * T ((7) * (D0000001113 H) + (6) * (D0000000123 H))) =
    ((-32)*z^1) * (D0000000003 (T H)) +
    ((5)*z^4) * (D0000000000 (T H)) +
    ((36)*z^0) * (D0000000013 (T H)) +
    ((70)*z^2) * (D0000000002 (T H)) +
    ((-70)*z^3) * (D0000000001 (T H)) +
    ((189)*z^2) * (D0000000011 (T H)) +
    ((-168)*z^1) * (D0000000111 (T H)) +
    ((42)*z^0) * (D0000001111 (T H)) +
    ((-144)*z^1) * (D0000000012 (T H)) +
    ((72)*z^0) * (D0000000112 (T H)) + z^10 * ((10)*z^3*T (D0000000001 H) +
    (45)*z^2*T (D0000000011 H) +
    (72)*z^1*T (D0000000111 H) +
    (42)*z^0*T (D0000001111 H) +
    (16)*z^2*T (D0000000002 H) +
    (36)*z^1*T (D0000000012 H) +
    (12)*z^1*T (D0000000003 H) +
    (108)*z^0*T (D0000000013 H) +
    (-36)*z^0*T (D0000000022 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000013 α β hi,expand0000000002 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi,expand0000001111 α β hi,expand0000000012 α β hi,expand0000000112 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Rr (P0000000013 h₀) <+|> Rr (P0000000002 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Rr (P0000001111 h₀) <+|> Rr (P0000000012 h₀) <+|> Rr (P0000000112 h₀) <+|> Ll m 10
theorem forced5 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T ((-28) * (D0000001113 H) + (9) * (D0000000033 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=8)
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  have eq : (36:Form k) * (z^8 * T ((-28) * (D0000001113 H) + (9) * (D0000000033 H))) =
    ((6)*z^1) * (D0000000003 (T H)) +
    ((2)*z^4) * (D0000000000 (T H)) +
    ((-14)*z^2) * (D0000000002 (T H)) +
    ((9)*z^0) * (D0000000022 (T H)) + z^10 * ((-3)*z^4*T (D0000000000 H) +
    (-20)*z^3*T (D0000000001 H) +
    (-54)*z^2*T (D0000000011 H) +
    (-72)*z^1*T (D0000000111 H) +
    (-42)*z^0*T (D0000001111 H) +
    (-24)*z^1*T (D0000000003 H) +
    (-108)*z^0*T (D0000000013 H)) := by
    rw [expand0000000003 α β hi,expand0000000000 α β hi,expand0000000002 α β hi,expand0000000022 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000000 h₀) <+|> Rr (P0000000002 h₀) <+|> Rr (P0000000022 h₀) <+|> Ll m 10
theorem forces0 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((D000111111 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=84) (by decide) (by decide))
  have eq : (84:Form k) * (z^7 * T ((D000111111 H))) =
    ((-9)*z^1) * (D000000003 (T H)) +
    ((4)*z^4) * (D000000000 (T H)) + z^9 * ((5)*z^4*T (D000000000 H) +
    (36)*z^3*T (D000000001 H) +
    (108)*z^2*T (D000000011 H) +
    (168)*z^1*T (D000000111 H) +
    (126)*z^0*T (D000001111 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Ll m 9
theorem forces1 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((D000011112 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=420) (by decide) (by decide))
  have eq : (420:Form k) * (z^7 * T ((D000011112 H))) =
    ((-3)*z^1) * (D000000003 (T H)) +
    ((4)*z^4) * (D000000000 (T H)) +
    ((24)*z^0) * (D000000013 (T H)) +
    ((-15)*z^3) * (D000000001 (T H)) + z^9 * ((-10)*z^4*T (D000000000 H) +
    (-60)*z^3*T (D000000001 H) +
    (-144)*z^2*T (D000000011 H) +
    (-168)*z^1*T (D000000111 H) +
    (-84)*z^0*T (D000001111 H) +
    (18)*z^2*T (D000000002 H) +
    (96)*z^1*T (D000000012 H) +
    (168)*z^0*T (D000000112 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Ll m 9
theorem forces2 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((D000001122 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=336) (by decide) (by decide))
  have eq : (336:Form k) * (z^7 * T ((D000001122 H))) =
    ((12)*z^1) * (D000000003 (T H)) +
    ((5)*z^4) * (D000000000 (T H)) +
    ((-24)*z^0) * (D000000013 (T H)) +
    ((-40)*z^3) * (D000000001 (T H)) +
    ((84)*z^2) * (D000000011 (T H)) +
    ((-56)*z^1) * (D000000111 (T H)) +
    ((14)*z^0) * (D000001111 (T H)) + z^9 * ((5)*z^4*T (D000000000 H) +
    (25)*z^3*T (D000000001 H) +
    (44)*z^2*T (D000000011 H) +
    (28)*z^1*T (D000000111 H) +
    (-16)*z^2*T (D000000002 H) +
    (-80)*z^1*T (D000000012 H) +
    (-112)*z^0*T (D000000112 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Ll m 9
theorem forces3 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((D000000222 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^7 * T ((D000000222 H))) =
    ((-45)*z^1) * (D000000003 (T H)) +
    ((-41)*z^4) * (D000000000 (T H)) +
    ((72)*z^0) * (D000000013 (T H)) +
    ((270)*z^3) * (D000000001 (T H)) +
    ((-540)*z^2) * (D000000011 (T H)) +
    ((420)*z^1) * (D000000111 (T H)) +
    ((-126)*z^0) * (D000001111 (T H)) + z^9 * ((-10)*z^4*T (D000000000 H) +
    (-45)*z^3*T (D000000001 H) +
    (-36)*z^2*T (D000000011 H) +
    (84)*z^1*T (D000000111 H) +
    (126)*z^0*T (D000001111 H) +
    (36)*z^2*T (D000000002 H) +
    (288)*z^1*T (D000000012 H) +
    (504)*z^0*T (D000000112 H) +
    (144)*z^0*T (D000000022 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Ll m 9
theorem forces4 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((D000001113 H) + (D000000123 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=672) (by decide) (by decide))
  have eq : (672:Form k) * (z^7 * T ((D000001113 H) + (D000000123 H))) =
    ((-14)*z^1) * (D000000003 (T H)) +
    ((1)*z^4) * (D000000000 (T H)) +
    ((16)*z^0) * (D000000013 (T H)) +
    ((27)*z^2) * (D000000002 (T H)) +
    ((-20)*z^3) * (D000000001 (T H)) +
    ((60)*z^2) * (D000000011 (T H)) +
    ((-56)*z^1) * (D000000111 (T H)) +
    ((14)*z^0) * (D000001111 (T H)) +
    ((-56)*z^1) * (D000000012 (T H)) +
    ((28)*z^0) * (D000000112 (T H)) + z^9 * ((5)*z^3*T (D000000001 H) +
    (20)*z^2*T (D000000011 H) +
    (28)*z^1*T (D000000111 H) +
    (14)*z^0*T (D000001111 H) +
    (8)*z^2*T (D000000002 H) +
    (16)*z^1*T (D000000012 H) +
    (6)*z^1*T (D000000003 H) +
    (48)*z^0*T (D000000013 H) +
    (-16)*z^0*T (D000000022 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000001 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000013 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000001 h₀) <+|> Rr (P000000011 h₀) <+|> Rr (P000000111 h₀) <+|> Rr (P000001111 h₀) <+|> Rr (P000000012 h₀) <+|> Rr (P000000112 h₀) <+|> Ll m 9
theorem forces5 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T ((-7) * (D000001113 H) + (3) * (D000000033 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=144) (by decide) (by decide))
  have eq : (144:Form k) * (z^7 * T ((-7) * (D000001113 H) + (3) * (D000000033 H))) =
    ((9)*z^1) * (D000000003 (T H)) +
    ((2)*z^4) * (D000000000 (T H)) +
    ((-18)*z^2) * (D000000002 (T H)) +
    ((12)*z^0) * (D000000022 (T H)) + z^9 * ((-5)*z^4*T (D000000000 H) +
    (-30)*z^3*T (D000000001 H) +
    (-72)*z^2*T (D000000011 H) +
    (-84)*z^1*T (D000000111 H) +
    (-42)*z^0*T (D000001111 H) +
    (-36)*z^1*T (D000000003 H) +
    (-144)*z^0*T (D000000013 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000002 α β hi,expand000000022 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P000000003 h₀) <+|> Rr (P000000000 h₀) <+|> Rr (P000000002 h₀) <+|> Rr (P000000022 h₀) <+|> Ll m 9
theorem forceten (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((D0000001113 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  have eq : (504:Form k) * (z^7 * T ((D0000001113 H))) =
    ((-1)*z^0) * (D0000000003 (T H)) +
    ((1)*z^1) * (D0000000002 (T H)) + z^8 * ((-6)*z^2*T (D0000000003 H) +
    (-54)*z^1*T (D0000000013 H) +
    (-216)*z^0*T (D0000000113 H)) := by
    rw [expand0000000003 α β hi,expand0000000002 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000002 h₀) <+|> Ll m 8
theorem forceeight (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=6)
  apply strip_unit (small_unit (n:=112) (by decide) (by decide))
  have eq : (112:Form k) * (z^6 * T ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))) =
    ((-200)*z^1) * (D00000003 (T H)) +
    ((19)*z^4) * (D00000000 (T H)) +
    ((280)*z^0) * (D00000013 (T H)) +
    ((480)*z^2) * (D00000002 (T H)) +
    ((-400)*z^3) * (D00000001 (T H)) +
    ((112)*z^0) * (D00000022 (T H)) +
    ((1260)*z^2) * (D00000011 (T H)) +
    ((-1064)*z^1) * (D00000111 (T H)) +
    ((210)*z^0) * (D00001111 (T H)) +
    ((-1344)*z^1) * (D00000012 (T H)) +
    ((672)*z^0) * (D00000112 (T H)) + z^9 * ((-25)*z^3*T (D00000000 H) +
    (-40)*z^2*T (D00000001 H) +
    (28)*z^1*T (D00000011 H) +
    (56)*z^0*T (D00000111 H) +
    (96)*z^1*T (D00000002 H) +
    (112)*z^0*T (D00000012 H) +
    (-192)*z^0*T (D00000003 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000001 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00000003 h₀) <+|> Rr (P00000000 h₀) <+|> Rr (P00000013 h₀) <+|> Rr (P00000002 h₀) <+|> Rr (P00000001 h₀) <+|> Rr (P00000022 h₀) <+|> Rr (P00000011 h₀) <+|> Rr (P00000111 h₀) <+|> Rr (P00001111 h₀) <+|> Rr (P00000012 h₀) <+|> Rr (P00000112 h₀) <+|> Ll m 9
theorem forcefive (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
  apply cancel_line (m:=min m 10) (w:=4)
  apply strip_unit (small_unit (n:=10) (by decide) (by decide))
  have eq : (10:Form k) * (z^4 * T ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H))) =
    ((-15)*z^2) * (D00003 (T H)) +
    ((-1)*z^0) * (D11111 (T H)) +
    ((-20)*z^0) * (D00023 (T H)) +
    ((60)*z^1) * (D00013 (T H)) +
    ((-30)*z^0) * (D00113 (T H)) +
    ((20)*z^1) * (D01111 (T H)) +
    ((20)*z^3) * (D00002 (T H)) +
    ((-5)*z^4) * (D00001 (T H)) +
    ((40)*z^1) * (D00022 (T H)) +
    ((-60)*z^2) * (D00111 (T H)) +
    ((40)*z^3) * (D00011 (T H)) +
    ((-20)*z^0) * (D01112 (T H)) +
    ((-120)*z^2) * (D00012 (T H)) +
    ((-30)*z^0) * (D00122 (T H)) +
    ((120)*z^1) * (D00112 (T H)) + z^10 * ((1)*z^0*T (D00000 H)) := by
    rw [expand00003 α β hi,expand11111 α β hi,expand00023 α β hi,expand00013 α β hi,expand00113 α β hi,expand01111 α β hi,expand00002 α β hi,expand00001 α β hi,expand00022 α β hi,expand00111 α β hi,expand00011 α β hi,expand01112 α β hi,expand00012 α β hi,expand00122 α β hi,expand00112 α β hi]
    simp only [map_add,map_mul,map_neg,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P00003 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P00002 h₀) <+|> Rr (P00001 h₀) <+|> Rr (P00022 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P00012 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00112 h₀) <+|> Ll m 10
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



theorem quadIter {F : Form k} (hi : Raw.index F≤0)
    (he : F.totalDegree=n) (hn : F≠0) (hj : j≤n) (hc : n<2130706433) :
    iter 0 j F ≠ 0 := by
  obtain ⟨x,hx,he'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hdeg : x.degree=n := he'.symm.trans he
  have hw := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at hw
  rw [deg_eq] at hdeg
  have hx' : x = Finsupp.single 0 (n-j) + Finsupp.single 0 j := by
    ext i
    fin_cases i <;> simp <;> omega
  have hh := mem_support_iff.mp hx
  rw [hx'] at hh
  have hd := nonzero_after 0 (by rw [Finsupp.single_eq_same];omega) hh
  intro hz
  exact hd (by simp [hz])


variable {F G : Form k}
structure QStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤10-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem QStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤10) : QStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem QStep.step (h : QStep H F n w) (i : Coord) : QStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega

structure QBase (H F : Form k) (n : ℕ) : Prop where
  mem : F∈box k 10 0 0
  cost : ∀ (P : Polynomial k) d, P.natDegree≤d → eval (state P) F≠0 →
      (eval (state P) F).natDegree+n*d≤altitude d H

theorem QStep.base (h : QStep H F n 0) : QBase H F n := by
  refine ⟨full_box.mpr ⟨h.size.trans (Nat.sub_le ..),h.index⟩,?_⟩
  intro P d hp hn
  have hh := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  exact (Nat.add_le_add_right (read_degree hp F) _).trans hh

theorem QBase.plus (h : QBase H F n) (g : QBase H G n) : QBase H (F+G) n := by
  refine ⟨Submodule.add_mem _ h.mem g.mem,?_⟩
  intro P d hp hn
  rw [map_add] at hn ⊢
  by_cases he : eval (state P) F=0
  · rw [he,zero_add] at hn ⊢
    exact g.cost P d hp hn
  by_cases hg : eval (state P) G=0
  · rw [hg,add_zero]
    exact h.cost P d hp he
  have h₁ := h.cost P d hp he
  have h₂ := g.cost P d hp hg
  have hd := Polynomial.natDegree_add_le (eval (state P) F) (eval (state P) G)
  omega

theorem QBase.minus (h : QBase H F n) : QBase H (-F) n := by
  refine ⟨Submodule.neg_mem _ h.mem,?_⟩
  intro P d hp hn
  rw [map_neg,neg_ne_zero] at hn
  rw [map_neg,Polynomial.natDegree_neg]
  exact h.cost P d hp hn

theorem QBase.times (h : QBase H F n) (c : ℕ) : QBase H ((c:Form k)*F) n := by
  induction c with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨Submodule.zero_mem _,fun _ _ _ he => (he (map_zero _)).elim⟩
  | succ c ih => rw [Nat.cast_succ,add_mul,one_mul];exact ih.plus h

theorem QBase.small (h : QBase H F n) (he : iter 0 (a+1) F=0) : F.totalDegree≤a := by
  by_contra! hn
  obtain ⟨hd,hi⟩ := full_box.mp h.mem
  have hf : F≠0 := by intro hh;rw [hh,totalDegree_zero] at hn;omega
  exact quadIter hi rfl hf hn (by omega) he

theorem Trace.collectQ (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hbase : QBase H F b) (hn : F≠0) (hdn : F.totalDegree≤n) (hn₁ : n≤10)
    (M κ : ℕ)
    (drop : ∀ i, lineX (grid ρ i)^(min (μ i) M - κ) ∣ tube (grid ρ i) (word ρ fam i) F) :
    (M-κ)*178344+(M-κ-n)*83800+b*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨_,hw⟩ := full_box.mp hbase.mem
  have hb : F.totalDegree ≤247 := by omega
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  let val := fun i => min (μ i) M - κ
  let v := fun i => if i∈J then val i else val i-n
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi) (drop i)
    have hdiv : lineX (grid ρ i)^(val i-n) ∣ F := by
      refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
      intro j hj
      exact dvd_trans (pow_dvd_pow _ (by unfold val;omega)) (flat_jet_iter hw (drop i) j)
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans (Nat.le_refl _)
  have hsum : (M-κ)*178344+(M-κ-n)*83800 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hi : (∑ _ : I,(M-κ-n)) = (M-κ-n)*262144 := by simp [IRSProfile.card_index,mul_comm]
    have hj : (∑ i : I, if i∈J then min (M-κ) n else (0:ℕ)) = min (M-κ) n *178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [show (M-κ)*178344+(M-κ-n)*83800=(M-κ-n)*262144+min (M-κ) n*178344 by omega,
      ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v val;split <;> omega)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

end Aster71.Swell
end
end SpotBalance
end

section
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Contact.Triple.QuadCut

theorem QStep.stop {F : Form k} (h : QStep H F 10 0) : pd 0 F = 0 := by
  have hd := (degreeOf_le_totalDegree F 0).trans h.size
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega
theorem Trace.getd0 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000111111 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000111111 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000111111 H))=0 := by
    have z0 : pd 0 (D0000111111 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z0,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced0 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getd1 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000011112 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000011112 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000011112 H))=0 := by
    have z1 : pd 0 (D0000011112 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z1,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced1 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getd2 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000001122 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000001122 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000001122 H))=0 := by
    have z2 : pd 0 (D0000001122 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z2,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced2 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getd3 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000000222 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000000222 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000000222 H))=0 := by
    have z3 : pd 0 (D0000000222 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z3,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced3 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getd4 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((7) * (D0000001113 H) + (6) * (D0000000123 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((7) * (D0000001113 H) + (6) * (D0000000123 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base.times 7).plus ((((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base.times 6))
  have hs : iter 0 1 ((7) * (D0000001113 H) + (6) * (D0000000123 H))=0 := by
    have z4 : pd 0 (D0000001113 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
    have z5 : pd 0 (D0000000123 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z4,z5,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced4 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getd5 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((-28) * (D0000001113 H) + (9) * (D0000000033 H))≠0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((-28) * (D0000001113 H) + (9) * (D0000000033 H)) 10 := by
    rw [neg_mul (28 : Form k)]
    simpa only [Nat.cast_ofNat,neg_mul] using ((((((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base.times 28).minus).plus ((((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base.times 9))
  have hs : iter 0 1 ((-28) * (D0000001113 H) + (9) * (D0000000033 H))=0 := by
    have z4 : pd 0 (D0000001113 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
    have z6 : pd 0 (D0000000033 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z4,z6,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 10 8
    (μ:=μ) (fun i => forced5 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets0 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((D000111111 H))=0) (hne : ((D000111111 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D000111111 H)) 9 := by
    simpa only [Nat.cast_ofNat,neg_mul] using ((((((((((QStep.start hu hb.le).step 1).step 1).step 1).step 1).step 1).step 1).step 0).step 0).step 0).base
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces0 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets1 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((D000011112 H))=0) (hne : ((D000011112 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D000011112 H)) 9 := by
    simpa only [Nat.cast_ofNat,neg_mul] using ((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).base
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces1 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets2 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((D000001122 H))=0) (hne : ((D000001122 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D000001122 H)) 9 := by
    simpa only [Nat.cast_ofNat,neg_mul] using ((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).base
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces2 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets3 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((D000000222 H))=0) (hne : ((D000000222 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D000000222 H)) 9 := by
    simpa only [Nat.cast_ofNat,neg_mul] using ((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces3 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets4 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((D000001113 H) + (D000000123 H))=0) (hne : ((D000001113 H) + (D000000123 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D000001113 H) + (D000000123 H)) 9 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).base.plus ((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base)
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces4 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.gets5 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 1 ((-7) * (D000001113 H) + (3) * (D000000033 H))=0) (hne : ((-7) * (D000001113 H) + (3) * (D000000033 H))≠0) :
    9*(131071+D.natDegree)+524288 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((-7) * (D000001113 H) + (3) * (D000000033 H)) 9 := by
    rw [neg_mul (7 : Form k)]
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).base.times 7).minus).plus (((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base.times 3))
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 9 7
    (μ:=μ) (fun i => forces5 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (9*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getten (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000001113 H))≠0) :
    10*(131071+D.natDegree)+262144 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000001113 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000001113 H))=0 := by
    have z4 : pd 0 (D0000001113 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z4,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 8 7
    (μ:=μ) (fun i => forceten _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.geteight (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 3 ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))=0) (hne : ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))≠0) :
    8*(131071+D.natDegree)+618832 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H)) 8 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).base.times 10).plus ((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).base.times 45)).plus ((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).base.times 16)).plus ((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).base.times 60)).plus ((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).base.times 144)).plus ((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).base.times 36))
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=2) hs) (by decide) 9 6
    (μ:=μ) (fun i => forceeight _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (8*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem Trace.getfive (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 5 ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H))=0) (hne : ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H))≠0) :
    5*(131071+D.natDegree)+1237664 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H)) 5 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).base.plus (((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).base.times 12)).plus (((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).base.times 8)).plus (((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).base.times 12)).plus (((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).base.times 72)).plus (((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).base.times 36))
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=4) hs) (by decide) 10 4
    (μ:=μ) (fun i => forcefive _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (5*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

end Aster71.Swell
end
end SpotBalance
end

section
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut

theorem qCancel {F : Form k} (n : ℕ) (hn : 0<n) (hu : n<2130706433)
    (he : (n:Form k)*F=0) : F=0 :=
  (mul_eq_zero.mp he).resolve_left (small_unit hn hu).ne_zero

theorem qLead {A B C : Form k} (h : 7*A+6*B=0) (h' : (-28)*A+9*C=0)
    (ha : A≠0) : 60*A+144*B+36*C≠0 := by
  intro hf
  apply ha
  apply qCancel 4 (by decide) (by decide)
  rw [Nat.cast_ofNat]
  linear_combination hf - 24*h - 4*h'

theorem qSecond {A B C : Form k} (h : A+B=0) (h' : (-7)*A+3*C=0)
    (hc : C≠0) : 12*A+72*B+36*C≠0 := by
  intro hf
  have ha : A=0 := by
    apply qCancel 24 (by decide) (by decide)
    rw [Nat.cast_ofNat]
    linear_combination hf - 72*h - 12*h'
  apply hc
  apply qCancel 3 (by decide) (by decide)
  rw [Nat.cast_ofNat]
  linear_combination h' + 7*ha

theorem qSlope (ha : (D0000001113 H)≠0) : 14≤topSlope H := by
  obtain ⟨x,hx⟩ := support_nonempty.mpr ha
  change x∈(iter 0 6 (iter 1 3 (iter 3 1 H))).support at hx
  have h := LineEight.step_mem 3 _ (LineEight.step_mem 1 _ (LineEight.step_mem 0 _ hx))
  refine le_trans ?_ (Finset.le_sup (f:=Finsupp.weight Bevel.slope) h)
  rw [Bevel.slope_eq,deg_eq]
  simp [Finsupp.single_apply]
  <;> omega

theorem Trace.qSmall (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (he : (D000000033 H)=0) :
    10*(131071+D.natDegree)+524288 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H (D33 H) 2 := ((QStep.start hu hb.le).step 3 |>.step 3).base
  have he' : iter 0 7 (D33 H)=0 := he
  have hv := τ.collectQ g hh hu hx (second_ne ht) (hx.small (a:=6) he') (by decide) 10 2
    (μ:=μ) (fun i => dvd_trans (pow_dvd_pow _ (by omega)) (partial_drop (partial_drop (hp i).divides)))
  have := τ.short
  omega


theorem Trace.qAny (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    let d := 131071+D.natDegree
    let q := fun M => (∑ i,(M-μ i)) + altitude d H
    10*d+524288≤q 10 ∨ 9*d+524288≤q 9 ∨
      (14≤topSlope H ∧ 10*d+262144≤q 8 ∧ 8*d+3*178344+83800≤q 9) := by
  dsimp only
  by_cases h10 : 10*(131071+D.natDegree)+524288≤(∑ i,(10-μ i))+altitude (131071+D.natDegree) H
  · exact Or.inl h10
  by_cases h9 : 9*(131071+D.natDegree)+524288≤(∑ i,(9-μ i))+altitude (131071+D.natDegree) H
  · exact Or.inr (Or.inl h9)
  have d1 : ((D0000011112 H))=0 := by
    by_contra hn
    exact h10 (τ.getd1 g hh hu hb hp hn)
  have d2 : ((D0000001122 H))=0 := by
    by_contra hn
    exact h10 (τ.getd2 g hh hu hb hp hn)
  have d3 : ((D0000000222 H))=0 := by
    by_contra hn
    exact h10 (τ.getd3 g hh hu hb hp hn)
  have d4 : ((7) * (D0000001113 H) + (6) * (D0000000123 H))=0 := by
    by_contra hn
    exact h10 (τ.getd4 g hh hu hb hp hn)
  have d5 : ((-28) * (D0000001113 H) + (9) * (D0000000033 H))=0 := by
    by_contra hn
    exact h10 (τ.getd5 g hh hu hb hp hn)
  by_cases ha : (D0000001113 H)≠0
  · have hne : ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))≠0 := by
      intro he
      have hx := congrArg (iter 0 2) he
      simp only [iter_more,iter_zero,pderiv_mul,map_add,numeral,map_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3] at hx
      exact qLead d4 d5 ha hx
    have hs : iter 0 3 ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))=0 := by
      have qq1 : pd 0 (D0000011112 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
      have qq2 : pd 0 (D0000001122 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
      have qq3 : pd 0 (D0000000222 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
      have qq4 : pd 0 (D0000001113 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
      have qq5 : pd 0 (D0000000123 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
      have qq6 : pd 0 (D0000000033 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
      simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,qq1,qq2,qq3,qq4,qq5,qq6]
    exact Or.inr (Or.inr ⟨qSlope ha,τ.getten g hh hu hb hp ha,τ.geteight g hh hu hb hp hs hne⟩)
  have ha := not_ne_iff.mp ha
  have hB : (D0000000123 H)=0 := by
    apply qCancel 6 (by decide) (by decide)
    simpa only [Nat.cast_ofNat,ha,mul_zero,zero_add] using d4
  have hC : (D0000000033 H)=0 := by
    apply qCancel 9 (by decide) (by decide)
    simpa only [Nat.cast_ofNat,ha,mul_zero,zero_add] using d5
  have s1 : ((D000011112 H))=0 := by
    by_contra hn
    exact h9 (τ.gets1 g hh hu hb hp (by
    simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]) hn)
  have s2 : ((D000001122 H))=0 := by
    by_contra hn
    exact h9 (τ.gets2 g hh hu hb hp (by
    simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]) hn)
  have s3 : ((D000000222 H))=0 := by
    by_contra hn
    exact h9 (τ.gets3 g hh hu hb hp (by
    simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]) hn)
  have s4 : ((D000001113 H) + (D000000123 H))=0 := by
    by_contra hn
    exact h9 (τ.gets4 g hh hu hb hp (by
    simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]) hn)
  have s5 : ((-7) * (D000001113 H) + (3) * (D000000033 H))=0 := by
    by_contra hn
    exact h9 (τ.gets5 g hh hu hb hp (by
    simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]) hn)
  by_cases hn : (D000000033 H)≠0
  · have hne : ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H))≠0 := by
      intro he
      have hx := congrArg (iter 0 4) he
      simp only [iter_more,iter_zero,pderiv_mul,map_add,numeral,map_zero,zero_mul,mul_zero,add_zero,zero_add,s1,s2,s3] at hx
      exact qSecond s4 s5 hn hx
    have hs : iter 0 5 ((D11112 H) + (12) * (D01122 H) + (8) * (D00222 H) + (12) * (D01113 H) + (72) * (D00123 H) + (36) * (D00033 H))=0 := by
      simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,d1,d2,d3,ha,hB,hC]
    have hv := τ.getfive g hh hu hb hp hs hne
    have := τ.short
    omega
  exact (h10 (τ.qSmall g hh hu ht hb hp (not_ne_iff.mp hn))).elim

end Aster71.Swell
end
end SpotBalance
end

section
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

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem forcex1 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((D0000011112 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  have eq : (252:Form k) * (z^7 * T ((D0000011112 H))) =
    ((1)*z^0) * (D0000000003 (T H)) +
    ((-1)*z^2) * (D0000000001 (T H)) + z^8 * ((-2)*z^3*T (D0000000002 H) +
    (-18)*z^2*T (D0000000012 H) +
    (-72)*z^1*T (D0000000112 H) +
    (-168)*z^0*T (D0000001112 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Ll m 8
theorem forcex2 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((D0000001122 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  have eq : (1008:Form k) * (z^7 * T ((D0000001122 H))) =
    ((7)*z^0) * (D0000000003 (T H)) +
    ((-10)*z^2) * (D0000000001 (T H)) +
    ((9)*z^1) * (D0000000011 (T H)) + z^8 * ((-6)*z^5*T (D0000000000 H) +
    (-45)*z^4*T (D0000000001 H) +
    (-144)*z^3*T (D0000000011 H) +
    (-252)*z^2*T (D0000000111 H) +
    (-252)*z^1*T (D0000001111 H) +
    (-126)*z^0*T (D0000011111 H) +
    (16)*z^3*T (D0000000002 H) +
    (108)*z^2*T (D0000000012 H) +
    (288)*z^1*T (D0000000112 H) +
    (336)*z^0*T (D0000001112 H) +
    (-36)*z^1*T (D0000000022 H) +
    (-288)*z^0*T (D0000000122 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Ll m 8
theorem forcex3 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((D0000000222 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=96) (by decide) (by decide))
  have eq : (96:Form k) * (z^7 * T ((D0000000222 H))) =
    ((12)*z^0) * (D0000000003 (T H)) +
    ((-20)*z^2) * (D0000000001 (T H)) +
    ((27)*z^1) * (D0000000011 (T H)) +
    ((-12)*z^0) * (D0000000111 (T H)) + z^8 * ((-7)*z^5*T (D0000000000 H) +
    (-60)*z^4*T (D0000000001 H) +
    (-216)*z^3*T (D0000000011 H) +
    (-420)*z^2*T (D0000000111 H) +
    (-462)*z^1*T (D0000001111 H) +
    (-252)*z^0*T (D0000011111 H) +
    (-4)*z^3*T (D0000000002 H) +
    (72)*z^1*T (D0000000112 H) +
    (168)*z^0*T (D0000001112 H) +
    (36)*z^1*T (D0000000022 H) +
    (144)*z^0*T (D0000000122 H)) := by
    rw [expand0000000003 α β hi,expand0000000001 α β hi,expand0000000011 α β hi,expand0000000111 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000011 h₀) <+|> Rr (P0000000111 h₀) <+|> Ll m 8
theorem forcex5 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T ((D0000000123 H)) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=7)
  apply strip_unit (small_unit (n:=864) (by decide) (by decide))
  have eq : (864:Form k) * (z^7 * T ((D0000000123 H))) =
    ((-8)*z^0) * (D0000000003 (T H)) +
    ((6)*z^1) * (D0000000002 (T H)) +
    ((5)*z^2) * (D0000000001 (T H)) +
    ((-9)*z^0) * (D0000000012 (T H)) + z^8 * ((6)*z^5*T (D0000000000 H) +
    (45)*z^4*T (D0000000001 H) +
    (144)*z^3*T (D0000000011 H) +
    (252)*z^2*T (D0000000111 H) +
    (252)*z^1*T (D0000001111 H) +
    (126)*z^0*T (D0000011111 H) +
    (18)*z^2*T (D0000000003 H) +
    (108)*z^1*T (D0000000013 H) +
    (216)*z^0*T (D0000000113 H) +
    (-8)*z^3*T (D0000000002 H) +
    (-54)*z^2*T (D0000000012 H) +
    (-144)*z^1*T (D0000000112 H) +
    (-168)*z^0*T (D0000001112 H) +
    (-108)*z^0*T (D0000000023 H)) := by
    rw [expand0000000003 α β hi,expand0000000002 α β hi,expand0000000001 α β hi,expand0000000012 α β hi]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact Rr (P0000000003 h₀) <+|> Rr (P0000000002 h₀) <+|> Rr (P0000000001 h₀) <+|> Rr (P0000000012 h₀) <+|> Ll m 8
theorem force00000033 (hi : Raw.index H≤6) (hf : fourth H=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00000033 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
  apply cancel_line (m:=min m 8) (w:=6)
  apply strip_unit (small_unit (n:=3024) (by decide) (by decide))
  have eq : (3024:Form k) * (z^6 * T (D00000033 H)) =
    ((176)*z^1) * (D00000003 (T H)) +
    ((13)*z^4) * (D00000000 (T H)) +
    ((-336)*z^0) * (D00000013 (T H)) +
    ((-220)*z^2) * (D00000002 (T H)) +
    ((-32)*z^3) * (D00000001 (T H)) +
    ((-126)*z^0) * (D00000022 (T H)) +
    ((-210)*z^2) * (D00000011 (T H)) +
    ((280)*z^1) * (D00000111 (T H)) +
    ((-35)*z^0) * (D00001111 (T H)) +
    ((840)*z^1) * (D00000012 (T H)) +
    ((-420)*z^0) * (D00000112 (T H)) +
    ((35)*z^6) * T (pd 0 (pd 0 (pd 0 (pd 0 (fourth H))))) + z^8 * ((70)*z^4*T (D00000000 H) +
    (260)*z^3*T (D00000001 H) +
    (322)*z^2*T (D00000011 H) +
    (112)*z^1*T (D00000111 H) +
    (-35)*z^0*T (D00001111 H) +
    (-176)*z^2*T (D00000002 H) +
    (-560)*z^1*T (D00000012 H) +
    (-504)*z^0*T (D00000112 H) +
    (312)*z^1*T (D00000003 H) +
    (672)*z^0*T (D00000013 H)) := by
    rw [expand00000003 α β hi,expand00000000 α β hi,expand00000013 α β hi,expand00000002 α β hi,expand00000001 α β hi,expand00000022 α β hi,expand00000011 α β hi,expand00000111 α β hi,expand00001111 α β hi,expand00000012 α β hi,expand00000112 α β hi]
    simp only [fourth,map_add,pderiv_mul,numeral,zero_mul,zero_add,map_mul,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _)) (by simp [hf])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _)
theorem force000000033 (hi : Raw.index H≤6) (hf : fourth H=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000000033 H) := by
  have h₀ := dvd_trans (pow_dvd_pow _ (min_le_left m 9)) h
  apply cancel_line (m:=min m 9) (w:=7)
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  have eq : (1440:Form k) * (z^7 * T (D000000033 H)) =
    ((69)*z^1) * (D000000003 (T H)) +
    ((9)*z^4) * (D000000000 (T H)) +
    ((-120)*z^0) * (D000000013 (T H)) +
    ((-96)*z^2) * (D000000002 (T H)) +
    ((-20)*z^3) * (D000000001 (T H)) +
    ((-44)*z^0) * (D000000022 (T H)) +
    ((-84)*z^2) * (D000000011 (T H)) +
    ((112)*z^1) * (D000000111 (T H)) +
    ((-14)*z^0) * (D000001111 (T H)) +
    ((336)*z^1) * (D000000012 (T H)) +
    ((-168)*z^0) * (D000000112 (T H)) +
    ((14)*z^7) * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (fourth H)))))) + z^9 * ((20)*z^4*T (D000000000 H) +
    (85)*z^3*T (D000000001 H) +
    (124)*z^2*T (D000000011 H) +
    (56)*z^1*T (D000000111 H) +
    (-14)*z^0*T (D000001111 H) +
    (-56)*z^2*T (D000000002 H) +
    (-208)*z^1*T (D000000012 H) +
    (-224)*z^0*T (D000000112 H) +
    (96)*z^1*T (D000000003 H) +
    (240)*z^0*T (D000000013 H)) := by
    rw [expand000000003 α β hi,expand000000000 α β hi,expand000000013 α β hi,expand000000002 α β hi,expand000000001 α β hi,expand000000022 α β hi,expand000000011 α β hi,expand000000111 α β hi,expand000001111 α β hi,expand000000012 α β hi,expand000000112 α β hi]
    simp only [fourth,map_add,pderiv_mul,numeral,zero_mul,zero_add,map_mul,map_ofNat]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))))) _) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)) (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))))) _)) (by simp [hf])) (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 9)) _)
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end

section
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut
theorem Trace.getx1 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000011112 H))≠0) :
    10*(131071+D.natDegree)+262144 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000011112 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000011112 H))=0 := by
    have z1 : pd 0 (D0000011112 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z1,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 8 7
    (μ:=μ) (fun i => forcex1 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv
theorem Trace.getx2 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000001122 H))≠0) :
    10*(131071+D.natDegree)+262144 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000001122 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000001122 H))=0 := by
    have z2 : pd 0 (D0000001122 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z2,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 8 7
    (μ:=μ) (fun i => forcex2 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv
theorem Trace.getx3 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000000222 H))≠0) :
    10*(131071+D.natDegree)+262144 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000000222 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000000222 H))=0 := by
    have z3 : pd 0 (D0000000222 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z3,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 8 7
    (μ:=μ) (fun i => forcex3 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv
theorem Trace.getx5 (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
     (hne : ((D0000000123 H))≠0) :
    10*(131071+D.natDegree)+262144 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((D0000000123 H)) 10 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base
  have hs : iter 0 1 ((D0000000123 H))=0 := by
    have z5 : pd 0 (D0000000123 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
    simp only [iter_next,iter_zero,map_add,map_neg,numeral,pderiv_mul,z5,mul_zero,zero_mul,add_zero,neg_zero]
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=0) hs) (by decide) 8 7
    (μ:=μ) (fun i => forcex5 _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (10*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

end Aster71.Swell
end
end SpotBalance
end

section
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1982000
set_option maxRecDepth 22000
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv

variable {χ ξ : ℕ} {fast cut : Bool} {rm : ℕ}

def Affine.WeakFloor (H : Form k) : Prop :=
  crest H=0 ∧ (D33 H).totalDegree=7

theorem weakFloor_seven
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hf : Affine.WeakFloor H) :
    262144+9*(131071+D.natDegree) ≤
      (∑ i,(7-μ i)) + altitude (131071+D.natDegree) H := by
  have h := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hf.1 hf.2
    (by decide) (by decide) (131071+D.natDegree)
  simpa only [show (7:ℕ)+2=9 by decide,Nat.mul_comm (131071+D.natDegree) 9] using h

theorem Trace.strongFloor_eight (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (ht : Clipped.endWeight H=2)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hb : H.totalDegree≤10) (hf : ¬Affine.WeakFloor H) :
    6*178344+3*(131071+D.natDegree) ≤
      (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hz : crest H=0
  case neg =>
    exact τ.crest_reserve g hh hu hz hp 8 (by decide)
  let F := pd 3 (D3 H)
  have hd : F.totalDegree≤8 := (degree_step 3 (degree_step 3 hb)).trans (by decide)
  by_cases hhigh : 7≤F.totalDegree
  · have hnot : F.totalDegree≠7 := fun he => hf ⟨hz,he⟩
    have he : (D33 H).totalDegree=8 := by change F.totalDegree=8; omega
    have hc := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz he
      (by decide) (by decide) (131071+D.natDegree)
    exact (by omega : 6*178344+3*(131071+D.natDegree)≤262144+(131071+D.natDegree)*(8+2)).trans hc
  have hl : F.totalDegree≤6 := by omega
  have hn : F≠0 := twice_ne ht
  have hw : Raw.index F≤0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by decide : 6≤247),hw.trans (by decide : 0≤106)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ)
    ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i∈J then μ i-2 else min (μ i-6) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-6) 2 ∣ F := by
      by_cases h8 : 8≤μ i
      · rw [min_eq_right (by omega : 2≤μ i-6)]
        exact crest_twice8 (hp i).divides h8 hu.le hz hl
      by_cases h7 : 7≤μ i
      · rw [show min (μ i-6) 2=1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : 6≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-6) 2=0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+4*178344 ≤ (∑ i,(8-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ))=262144*2 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 4 else (0:ℕ))=178344*4 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul]
    rw [Nat.mul_comm 2 262144,Nat.mul_comm 4 178344,←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold v; split_ifs <;> omega
  have he := twice_height hn (131071+D.natDegree)
  change altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H at he
  have hshort := τ.short
  omega

end Aster71.Swell
end
end
end

section
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut

theorem Trace.qBetter (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    let d := 131071+D.natDegree
    let q := fun M => (∑ i,(M-μ i)) + altitude d H
    8*d+524286≤q 8 ∨ 9*d+524288≤q 9 ∨
      (8*d+3*178344+83800≤q 9 ∧ 6*178344+3*d≤q 8) := by
  dsimp only
  by_cases h8 : 8*(131071+D.natDegree)+524286≤(∑ i,(8-μ i))+altitude (131071+D.natDegree) H
  · exact Or.inl h8
  by_cases h9 : 9*(131071+D.natDegree)+524288≤(∑ i,(9-μ i))+altitude (131071+D.natDegree) H
  · exact Or.inr (Or.inl h9)
  have hh₀ := τ.short
  have t1 : (D0000011112 H)=0 := by
    by_contra hn
    have hv := τ.getx1 g hh hu hb hp hn
    omega
  have t2 : (D0000001122 H)=0 := by
    by_contra hn
    have hv := τ.getx2 g hh hu hb hp hn
    omega
  have t3 : (D0000000222 H)=0 := by
    by_contra hn
    have hv := τ.getx3 g hh hu hb hp hn
    omega
  have t4 : (D0000001113 H)=0 := by
    by_contra hn
    have hv := τ.getten g hh hu hb hp hn
    omega
  have t5 : (D0000000123 H)=0 := by
    by_contra hn
    have hv := τ.getx5 g hh hu hb hp hn
    omega
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · by_contra! hlo
    have t6 : (D0000000033 H)=0 := by
      by_contra hc
      have hne : ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))≠0 := by
        intro he
        have hx := congrArg (iter 0 2) he
        simp only [iter_more,iter_zero,pderiv_mul,map_add,numeral,map_zero,zero_mul,mul_zero,add_zero,zero_add,t1,t2,t3,t4,t5] at hx
        exact hc (qCancel 36 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hx))
      have hs : iter 0 3 ((10) * (D00011112 H) + (45) * (D00001122 H) + (16) * (D00000222 H) + (60) * (D00001113 H) + (144) * (D00000123 H) + (36) * (D00000033 H))=0 := by
        have qq1 : pd 0 (D0000011112 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
        have qq2 : pd 0 (D0000001122 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
        have qq3 : pd 0 (D0000000222 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
        have qq4 : pd 0 (D0000001113 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
        have qq5 : pd 0 (D0000000123 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
        have qq6 : pd 0 (D0000000033 H) = 0 := QStep.stop (((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
        simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,qq1,qq2,qq3,qq4,qq5,qq6]
      have hv := τ.geteight g hh hu hb hp hs hne
      omega
    have hf : fourth H=0 := by
      by_contra he
      have hx : QBase H (fourth H) 4 := by
        unfold Triple.fourth
        simpa only [Nat.cast_ofNat] using ((((((((((QStep.start hu hb.le).step 2).step 2).step 1).step 1).base.times 24).plus ((((((QStep.start hu hb.le).step 2).step 2).step 2).step 0).base.times 32)).plus ((((((QStep.start hu hb.le).step 3).step 1).step 1).step 1).base.times 24)).plus ((((((QStep.start hu hb.le).step 3).step 2).step 1).step 0).base.times 288)).plus ((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).base.times 216))
      have hs : iter 0 6 (fourth H)=0 := by
        unfold Triple.fourth
        simp only [iter_more,iter_zero,pderiv_mul,map_add,numeral,zero_mul,mul_zero,add_zero,zero_add,t2,t3,t4,t5,t6]
      have hv := τ.collectQ g hh hu hx he (hx.small (a:=5) hs) (by decide) 9 3 (μ:=μ)
        (fun i => fourth_drop hu.le (hp i).divides)
      omega
    have w9 : (D000000033 H)=0 := by
      by_contra he
      have hx : QBase H (D000000033 H) 9 := ((((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).step 0).base
      have hs : iter 0 1 (D000000033 H)=0 := t6
      have hv := τ.collectQ g hh hu hx he (hx.small (a:=0) hs) (by decide) 9 7 (μ:=μ)
        (fun i => force000000033 _ _ hu.le hf (hp i).divides)
      omega
    have w8 : (D00000033 H)=0 := by
      by_contra he
      have hx : QBase H (D00000033 H) 8 := (((((((((QStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).base
      have hs : iter 0 1 (D00000033 H)=0 := w9
      have hv := τ.collectQ g hh hu hx he (hx.small (a:=0) hs) (by decide) 8 6 (μ:=μ)
        (fun i => force00000033 _ _ hu.le hf (hp i).divides)
      omega
    have hx : QBase H (D33 H) 2 := ((QStep.start hu hb.le).step 3 |>.step 3).base
    have hs : iter 0 6 (D33 H)=0 := w8
    have hv := τ.collectQ g hh hu hx (second_ne ht) (hx.small (a:=5) hs) (by decide) 9 2
      (μ:=μ) (fun i => dvd_trans (pow_dvd_pow _ (by omega)) (partial_drop (partial_drop (hp i).divides)))
    omega
  · apply τ.strongFloor_eight g hh hu ht hp hb.le
    rintro ⟨hc,he⟩
    have hne : (D000000033 H)≠0 :=
      quadIter (index_lo 3 (index_lo 3 hu.le)) he (second_ne ht) (by decide : 7≤7) (by decide)
    have t6 : (D0000000033 H)=0 := by
      have hv := he.le
      have hd := (degree_step 0 (degree_step 0 (degree_step 0 (degree_step 0 (degree_step 0 (degree_step 0 (degree_step 0 hv)))))))
      apply pderiv_eq_zero_of_notMem_vars
      rw [mem_vars_iff_degreeOf_ne_zero]
      exact not_not.mpr (Nat.eq_zero_of_le_zero ((degreeOf_le_totalDegree _ _).trans hd))
    have s3 : ((D000000222 H))=0 := by
      by_contra hn
      exact h9 (τ.gets3 g hh hu hb hp (by simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,t3,t4,t5,t6]) hn)
    have s4 : ((D000001113 H) + (D000000123 H))=0 := by
      by_contra hn
      exact h9 (τ.gets4 g hh hu hb hp (by simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,t3,t4,t5,t6]) hn)
    have s5 : ((-7) * (D000001113 H) + (3) * (D000000033 H))=0 := by
      by_contra hn
      exact h9 (τ.gets5 g hh hu hb hp (by simp only [iter_more,iter_zero,pderiv_mul,map_add,map_neg,numeral,neg_zero,zero_mul,mul_zero,add_zero,zero_add,t3,t4,t5,t6]) hn)
    have hz := congrArg (iter 0 6) hc
    simp only [Triple.crest,iter_more,iter_zero,map_neg,pderiv_mul,map_add,numeral,map_zero,neg_eq_zero,zero_mul,mul_zero,add_zero,zero_add,s3] at hz
    apply hne
    apply qCancel 540 (by decide) (by decide)
    rw [Nat.cast_ofNat]
    linear_combination 7*hz - 504*s4 - 72*s5

theorem Trace.quad_ten (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree=10) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    let d := 131071+D.natDegree
    let q := fun M => (∑ i,(M-μ i)) + altitude d H
    ((10*d+524288≤q 10 ∧ 8*d+524286≤q 8) ∨
      (10*d+524288≤q 10 ∧ 8*d+3*178344+83800≤q 9 ∧ 6*178344+3*d≤q 8)) ∨
      9*d+524288≤q 9 ∨
      (14≤topSlope H ∧ 10*d+262144≤q 8 ∧ 8*d+3*178344+83800≤q 9) := by
  dsimp only
  rcases τ.qAny g hh hu ht hb hp with h|h
  · rcases τ.qBetter g hh hu ht hb hp with v|v|v
    · exact Or.inl (Or.inl ⟨h,v⟩)
    · exact Or.inr (Or.inl v)
    · exact Or.inl (Or.inr ⟨h,v⟩)
  exact Or.inr h

end Aster71.Swell
end
end SpotBalance
end
end
end UnitQFinal

section UnitNoElevenLow
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut


theorem noElevenLow (hu : Raw.index H=6) (hs : topSlope H≤12)
    (hz : fourth H=0) (hf : (pd 3 (pd 3 H)).totalDegree=8) : False := by
  let W : Form k :=
    24 * pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
    32 * pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
    24 * pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
    288 * pd 0 (pd 1 (pd 2 (pd 3 (H))))
  have hw : W ∈ box k 5 0 0 := by
    have hd' (a b c d : Coord) (ht : 7≤Bevel.slope a+Bevel.slope b+Bevel.slope c+Bevel.slope d) :
        (pd a (pd b (pd c (pd d H)))).totalDegree≤5 := by
      apply le_trans (slope_range _).1
      have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
      have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
      have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
      have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
      unfold topSlope at hs ⊢
      omega
    have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 7≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) :
        pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
      have ht := index_lo i (index_lo j (index_lo q (index_lo o hu.le)))
      exact full_box.mpr ⟨hd' _ _ _ _ hv.2,by omega⟩
    unfold W
    have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 7≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) (t : ℕ) :
        (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
      induction t with
      | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
      | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q o hv)
    exact
      (Submodule.add_mem _
      (Submodule.add_mem _
      (Submodule.add_mem _
      (by simpa only [Nat.cast_ofNat] using step 1 1 2 2 (by decide) 24)
      (by simpa only [Nat.cast_ofNat] using step 0 2 2 2 (by decide) 32))
      (by simpa only [Nat.cast_ofNat] using step 1 1 1 3 (by decide) 24))
      (by simpa only [Nat.cast_ofNat] using step 0 1 2 3 (by decide) 288))
  let F := pd 3 (pd 3 H)
  have hi : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hn : F ≠ 0 := by intro he;change F.totalDegree=8 at hf;rw [he,totalDegree_zero] at hf;omega
  obtain ⟨x,hx,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => y.degree)
  have hd : x.degree=8 := he.symm.trans hf
  have h0 : ord x ≤ 0 := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at h0
  rw [deg_eq] at hd
  have eq : x=Finsupp.single 0 8 := by
    ext j
    fin_cases j <;> norm_num [Finsupp.single_apply] <;> omega
  rw [eq,MvPolynomial.mem_support_iff] at hx
  let y : Shape := Finsupp.single 0 6
  have hy : W.coeff y=0 := by
    by_contra hm
    have hp := (le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)).trans (full_box.mp hw).1
    simp [y] at hp
  change W+216*pd 0 (pd 0 F)=0 at hz
  have hp := congrArg (fun p : Form k => p.coeff y) hz
  have hv (n : ℕ) (h : 0<n ∧ n≤216) : (n:Polynomial k)≠0 :=
    (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 n).not.mpr (Nat.not_dvd_of_pos_of_lt h.1 (by omega))
  have h216 : (216:Polynomial k) ≠ 0 := by exact_mod_cast hv 216 (by decide)
  have h8 : (8:Polynomial k) ≠ 0 := by exact_mod_cast hv 8 (by decide)
  have h7 : (7:Polynomial k) ≠ 0 := by exact_mod_cast hv 7 (by decide)
  change W.coeff y+(216*pd 0 (pd 0 F)).coeff y=0 at hp
  rw [hy,zero_add] at hp
  rw [show (216:Form k)=C 216 by rw [map_ofNat],coeff_C_mul,coeff_pderiv,coeff_pderiv] at hp
  norm_num [y,← Finsupp.single_add] at hp
  rcases hp with he|((he|he)|he)
  · exact h216 he
  · exact hx he
  · exact h8 he
  · exact h7 he
end Aster71.Swell
end
end SpotBalance
end UnitNoElevenLow
