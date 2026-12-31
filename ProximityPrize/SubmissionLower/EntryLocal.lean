import ProximityPrize.SubmissionLower.EntryCurve
import ProximityPrize.SubmissionLower.Arc010
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l:ℕ}{H:MvPolynomial Coord E}
 {f:Family}{ι:K →+* E}{u:E}{j₀:K→ Coord→E}
 {T:Finset K}{B₀:Box Coord}{r:MidRate}{b:f.MidBasis}
/-- A short equation on the samples need not be the equation defining the
ambient variety. A component off the equation is bounded by cutting once.
On a component in the equation, use the last variable locally. -/
theorem JetData.smallEquation_curve[CharP E 2130706433]
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 126)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hH:H≠0)(ha:H.totalDegree≤146)(hw:WeightCap Fin.val 62 H)
  (hv:∀z∈T,eval (j₀ z) H=0):
  RateCap (B₀.chart E) ⊥ T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hh:H∈P
 · let i:=H.vars.max' (has_variable hp.ne_top hh hH)
   have hi:i∈H.vars:=max'_mem _ _
   have hq:Law H i 146 62:=⟨ha,hw,fun _ hz=>le_max' _ _ hz⟩
   have hj:=hjet.sub (show T⊆T from fun _ hz=>hz) (show i≤3 by omega)
   exact hj.mid_curve hq hi (by decide:146<2130706433) he (by decide)
    (by omega) hr hn hl P ((Ideal.span_singleton_le_iff_mem _).mpr hh) hp hd
 have hallow:Allowed (B₀.chart E) H (1/(l:ℚ)):=by
  have hpos:=he.pos
  refine⟨l,1,hpos,B₀.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact(WeightCap.of_total ha).mono (by decide)
  · rw[he.second,one_mul]
    exact hw.mono (by decide)
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 have hcut:=curve_cut (v:=fun _=>1) hjet.inj hp hd hh hallow (fun z hz=>by
  apply Ideal.mem_sup_right
  rw[thick_one,aeval_eq_eval]
  exact hv z hz)
 refine cap_mono hcut (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hd.le))
 exact div_le_div_of_nonneg_right (by linarith [show(0:ℚ)≤r.c by positivity]:(1:ℚ)≤r.c+1) (by positivity)

end Aster71
end
