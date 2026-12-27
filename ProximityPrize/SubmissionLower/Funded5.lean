import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.DoubleSeed5
import ProximityPrize.SubmissionLower.Firm5List0
import ProximityPrize.SubmissionLower.Firm5List1
import ProximityPrize.SubmissionLower.Firm5List2
import ProximityPrize.SubmissionLower.Firm5List3
import ProximityPrize.SubmissionLower.HingeGross
import ProximityPrize.SubmissionLower.DebitHigh
import ProximityPrize.SubmissionLower.DebitEnd
import ProximityPrize.SubmissionLower.DebitTen
import ProximityPrize.SubmissionLower.DebitEleven
import ProximityPrize.SubmissionLower.DebitExtra
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid5x2 : Funded 2 5 := by
  refine ⟨21592000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x2,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_2_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_2_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_2_3_30⟩,
    ⟨31,3,8802000000000000,Or.inr Biv.owed5_2_3_31⟩,
    ⟨32,3,8802000000000000,Or.inr Biv.owed5_2_3_32⟩,
    ⟨28,4,11736000000000000,Or.inr Biv.owed5_2_4_28⟩,
    ⟨29,4,11736000000000000,Or.inr Biv.owed5_2_4_29⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 506936446087363222571191369728, 322379911118166551429120, 19210667160502272],⟨by decide, by decide, Biv.reduced_5_2⟩, Passfirm5x2.valid, ?_⟩
  decide +kernel

theorem paid5x3 : Funded 3 5 := by
  refine ⟨21593000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x3,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_3_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_3_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_3_3_30⟩,
    ⟨31,3,8802000000000000,Or.inr Biv.owed5_3_3_31⟩,
    ⟨28,4,11736000000000000,Or.inr Biv.owed5_3_4_28⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 31567471001777197009927667712, 20148456214509257752576, 1196268651020288],⟨by decide, by decide, Biv.reduced_5_3⟩, Passfirm5x3.valid, ?_⟩
  decide +kernel

theorem paid5x4 : Funded 4 5 := by
  refine ⟨21593000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x4,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_4_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_4_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_4_3_30⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 1856910058928070412348686336, 1258990283030676897792, 70368744177664],⟨by decide, by decide, Biv.reduced_5_4⟩, Passfirm5x4.valid, ?_⟩
  decide +kernel

theorem paid5x5 : Funded 5 5 := by
  refine ⟨35139000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x5,187,78,[⟨28,3,8283000000000000,Or.inr Biv.owed5_5_3_28⟩,
    ⟨29,3,8283000000000000,Or.inr Biv.owed5_5_3_29⟩],
    finalPath [108172851219475575588521278177280, 8112963821311904509335080796160, 123310433600692175820029952, 78686892689417306112, 4398046511104],⟨by decide, by decide, Biv.reduced_5_5⟩, Passfirm5x5.valid, ?_⟩
  decide +kernel

theorem paid5x6 : Funded 6 5 := by
  refine ⟨48687000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x6,187,78,[⟨28,3,7761000000000000,Or.inr Biv.owed5_6_3_28⟩],
    finalPath [108172851219475575594018836316160, 507060238831994031833442418688, 7706902100043260988751872, 4917930793088581632],⟨by decide, by decide, Biv.reduced_5_6⟩, Passfirm5x6.valid, ?_⟩
  decide +kernel

theorem paid5x7 : Funded 7 5 := by
  refine ⟨62234000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x7,187,78,[],
    finalPath [108172851219475575594018836316160, 31691265000786603284428357632, 481681381252703811796992, 307370674568036352],⟨by decide, by decide, Biv.reduced_5_7⟩, Passfirm5x7.valid, ?_⟩
  decide +kernel

theorem paid5x8 : Funded 8 5 := by
  refine ⟨75781000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x8,187,78,[],
    finalPath [6760803201217223474626177269760, 1980704062855407479937957888, 30105086328293988237312, 19210667160502272],⟨by decide, by decide, Biv.reduced_5_8⟩, Passfirm5x8.valid, ?_⟩
  decide +kernel

theorem paid5x9 : Funded 9 5 := by
  refine ⟨89329000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x9,187,78,[],
    finalPath [591570280106507054021200576512, 123794003928538009164709888, 1888485424571785150464, 1200666697531392, 67108864],⟨by decide, by decide, Biv.reduced_5_9⟩, Passfirm5x9.valid, ?_⟩
  decide +kernel

theorem paid5x10 : Funded 10 5 := by
  refine ⟨102876000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x10,187,78,[],
    finalPath [36973142506656690874982858752, 7737125245533626717831168, 118030339473823236096, 75041668595712, 4456448],⟨by decide, by decide, Biv.reduced_5_10⟩, Passfirm5x10.valid, ?_⟩
  decide +kernel

theorem paid5x11 : Funded 11 5 := by
  refine ⟨116430000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x11,187,78,[⟨11,5,8590000000000000,Or.inl Swell.owed5_11_5_11⟩],
    finalPath [2310821406666043179686428672, 483570327845851669856256, 7376896973028196352, 4672924418048, 279552],⟨by decide, by decide, Biv.reduced_5_11⟩, Passfirm5x11.valid, ?_⟩
  decide +kernel

theorem paid5x12 : Funded 12 5 := by
  refine ⟨129970000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x12,187,78,[⟨10,5,7725000000000000,Or.inl Swell.owed5_12_5_10⟩,
    ⟨11,5,7725000000000000,Or.inl Swell.owed5_12_5_11⟩,
    ⟨12,5,7725000000000000,Or.inl Swell.owed5_12_5_12⟩],
    finalPath [144426337916627698730401792, 30223145490365729366016, 461056060814262272, 292057776128, 17408],⟨by decide, by decide, Biv.reduced_5_12⟩, Passfirm5x12.valid, ?_⟩
  decide +kernel

theorem paid5x13 : Funded 13 5 := by
  refine ⟨143520000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x13,187,78,[⟨9,5,6855000000000000,Or.inl Swell.owed5_13_5_9⟩,
    ⟨10,5,6855000000000000,Or.inl Swell.owed5_13_5_10⟩,
    ⟨11,5,6855000000000000,Or.inl Swell.owed5_13_5_11⟩,
    ⟨12,5,6855000000000000,Or.inl Swell.owed5_13_5_12⟩,
    ⟨13,5,6855000000000000,Or.inl Swell.owed5_13_5_13⟩],
    finalPath [9026646119789231163310080, 1888946593147858083840, 31525200451731456, 18253611008, 1024],⟨by decide, by decide, Biv.reduced_5_13⟩, Passfirm5x13.valid, ?_⟩
  decide +kernel

theorem paid5x14 : Funded 14 5 := by
  refine ⟨157070000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x14,187,78,[⟨8,5,5985000000000000,Or.inl Swell.owed5_14_5_8⟩,
    ⟨9,5,5985000000000000,Or.inl Swell.owed5_14_5_9⟩,
    ⟨10,5,5985000000000000,Or.inl Swell.owed5_14_5_10⟩,
    ⟨11,5,5985000000000000,Or.inl Swell.owed5_14_5_11⟩,
    ⟨12,5,5985000000000000,Or.inl Swell.owed5_14_5_12⟩,
    ⟨13,5,5985000000000000,Or.inl Swell.owed5_14_5_13⟩],
    finalPath [564165382486826947706880, 118059162071741128704, 191260256, 18325176320],⟨by decide, by decide, Biv.reduced_5_14⟩, Passfirm5x14.valid, ?_⟩
  decide +kernel

theorem paid5x15 : Funded 15 5 := by
  refine ⟨112000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x15,187,78,[⟨11,5,8875000000000000,Or.inl Swell.owed5_15_5_11⟩,
    ⟨12,5,8875000000000000,Or.inl Swell.owed5_15_5_12⟩],
    finalPath [35260336405426558992384, 7378697629483794432, 783294660608],⟨by decide, by decide, Biv.reduced_5_15⟩, Passfirm5x15.valid, ?_⟩
  decide +kernel

theorem paid5x16 : Funded 16 5 := by
  refine ⟨115100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x16,187,78,[⟨11,5,8675000000000000,Or.inl Swell.owed5_16_5_11⟩],
    finalPath [2203771025339042496512, 461168601842712576, 783294660608],⟨by decide, by decide, Biv.reduced_5_16⟩, Passfirm5x16.valid, ?_⟩
  decide +kernel

theorem paid5x17 : Funded 17 5 := by
  refine ⟨117700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x17,187,78,[],
    finalPath [137735689083572715520, 28823037615144960, 783395323904],⟨by decide, by decide, Biv.reduced_5_17⟩, Passfirm5x17.valid, ?_⟩
  decide +kernel

theorem paid5x18 : Funded 18 5 := by
  refine ⟨118800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x18,187,78,[],
    finalPath [8608480567605854208, 1801439850946560, 27481079808],⟨by decide, by decide, Biv.reduced_5_18⟩, Passfirm5x18.valid, ?_⟩
  decide +kernel

theorem paid5x19 : Funded 19 5 := by
  refine ⟨145000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x19,187,78,[],
    finalPath [538030035475365888, 112589990682624, 3060137984],⟨by decide, by decide, Biv.reduced_5_19⟩, Passfirm5x19.valid, ?_⟩
  decide +kernel

theorem fund5 (b : ℕ) (hl : 2≤b) (hh : b≤19)  : Funded b 5 := by
  interval_cases b
  · exact paid5x2
  · exact paid5x3
  · exact paid5x4
  · exact paid5x5
  · exact paid5x6
  · exact paid5x7
  · exact paid5x8
  · exact paid5x9
  · exact paid5x10
  · exact paid5x11
  · exact paid5x12
  · exact paid5x13
  · exact paid5x14
  · exact paid5x15
  · exact paid5x16
  · exact paid5x17
  · exact paid5x18
  · exact paid5x19

end Aster71.Tests
end
