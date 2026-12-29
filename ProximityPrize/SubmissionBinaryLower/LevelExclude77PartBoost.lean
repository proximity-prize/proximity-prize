import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLines
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
variable {t n m v db dt du ix back j l g boost cut q h ds yy F E extra : ℚ}
theorem Cost.noBoost (c:Cost t n m v db dt du ix back j l g boost cut q h ds yy F E extra) :
 Cost t n m v db dt du ix back j l g 0 cut q h ds yy F E extra:=
 ⟨c.sDeg,c.qDeg,c.sl,c.cut0,mul_nonneg (by norm_num) c.cut0,c.j0,c.l0,c.spend,c.earn⟩
theorem Line.noBoost (b:Line t n m v db dt du ix back j l g boost cut q h ds yy F E) :
 Line t n m v db dt du ix back j l g 0 cut q h ds yy F E:=
 ⟨b.toCost.noBoost,b.dn,b.qn,b.hn,b.hits,b.zt,b.zn,b.zm,b.zv,b.zdb,b.zdt,b.zdu,b.zix,
  b.zback,b.zj,b.zl,b.zg,le_rfl⟩
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
