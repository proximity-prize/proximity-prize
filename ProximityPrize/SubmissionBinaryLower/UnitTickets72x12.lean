import ProximityPrize.SubmissionBinaryLower.UnitChain72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
private theorem unitBuy851x8row0 : UnitChain72 335897 506177 2400000000000000 851:=by
 refine unitStep72 2096301 16500 335 428147 551491 335 2358 528060 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x8row1 : UnitChain72 338197 501531 2400000000000000 851:=by
 refine unitStep72 2096301 16500 337 428147 546847 337 2250 496383 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x8 {l c:ℕ} (lo:851≤c) (s:8*l≤c):UnitCoupon72 l c 2400000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(120103),2062,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x8row1
private theorem unitBuy851x7row0 : UnitChain72 349000 506767 3000000000000000 851:=by
 refine unitStep72 2096301 16500 348 428147 552094 348 2358 528060 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x7row1 : UnitChain72 351300 502121 3000000000000000 851:=by
 refine unitStep72 2096301 16500 350 428147 547450 350 2250 496383 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x7 {l c:ℕ} (lo:851≤c) (s:7*l≤c):UnitCoupon72 l c 3000000000000000:=by
 refine ⟨⟨_,?_,_,ticket54_67008,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(107000),2357,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x7row1
private theorem unitBuy851x36row0 : UnitChain72 268667 502969 90000010000 851:=by
 refine unitStep72 2096301 16500 268 428147 548216 268 80000000000 26101818495241 262333 (by decide +kernel) ?_
 exact unitEnd72
private theorem unitBuy851x36row1 : UnitChain72 270967 498323 90000010000 851:=by
 refine unitStep72 2096301 16500 270 428147 543572 270 80000000000 25908488392633 262333 (by decide +kernel) ?_
 exact unitEnd72
theorem unitBuy851x36 {l c:ℕ} (lo:851≤c) (s:36*l≤c):UnitCoupon72 l c 90000010000:=by
 refine ⟨⟨_,?_,_,ticket54_186596,by unfold Credit54;omega⟩,?_⟩
 ·decide
 intro cap
 refine ⟨(187333),458,by omega,by omega,?_,?_⟩
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row0
 ·exact unitShrink72 (by exact_mod_cast lo) unitBuy851x36row1
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
