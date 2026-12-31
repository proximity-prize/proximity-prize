import ProximityPrize.SubmissionLower.EntryCurve
import ProximityPrize.SubmissionLower.Arc010
import ProximityPrize.SubmissionLower.StationaryFast
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Contact.JointSeed
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l w:ℕ}{H Q:MvPolynomial Coord E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T:Finset K}{B:Box Coord}{r:MidRate}{b:f.MidBasis}
/-- Prolong an equation from an earlier jet through the third jet. The last
prolongation is linear in the new variable, preserving the rate exactly. -/
theorem JetData.linear_law(hj:JetData f ι u d j T 3 n)
  (hQ:Law Q i 292 w)(hi:i<3)(hw:w-i.val≤125)
  (hv:∀z∈T,eval (j z) Q=0):
  ∃F:MvPolynomial Coord E,F.totalDegree≤292∧WeightCap Fin.val 128 F ∧
   pderiv 3 F=pderiv i Q∧pderiv 3 (pderiv 3 F)=0 ∧
   ∀z∈T,eval (j z) F=0:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a 292 (w+1):=hQ.next (follows ha)
  have hF':pderiv a F=pderiv i Q:=prolong_pd d hQ.upper ha
  have hz (z:K) (hz:z∈T):eval (j z) F=0:=
   prolong_value hQ.upper (follows ha) ((hj.aligned z hz).sub (by omega)) (hv z hz)
  by_cases e:a=3
  · rw[e] at hF'
    exact⟨F,hF.ordinary,hF.index.mono (by omega),hF',
     by rw[hF'];exact(active_pd (j:=i) hQ.upper).silent hi,hz⟩
  obtain⟨G,hg,hw',hs,hs',hv'⟩:=
   ih (3-a.val) (by omega) hF (by omega) (by omega) hz rfl
  exact⟨G,hg,hw',hs.trans hF',hs',hv'⟩

theorem JetData.plane_curve[CharP E 2130706433]
  (hj:JetData f ι u d j T 3 n)(he:Speeds B l 291 126)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hH:H≠0)(ha:H.totalDegree≤292)(hw:WeightCap Fin.val 125 H)
  (hi:3∉H.vars)(hv:∀z∈T,eval (j z) H=0):
  RateCap (B.chart E) ⊥ T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hh:H∈P
 · let i:=H.vars.max' (has_variable hp.ne_top hh hH)
   have hmem:i∈H.vars:=max'_mem _ _
   have hi':i<3:=by
    have:i≠3:=fun hx=>hi (hx ▸ hmem)
    omega
   have hq:Law H i 292 125:=⟨ha,hw,fun _ hz=>le_max' _ _ hz⟩
   obtain⟨Q,k,t,hQ,hk,ht,hP,hsep⟩:=hq.descend hmem (by decide:292<2130706433)
    hp.ne_top hh
   let A:=incident P T j
   have hs:A⊆T:=incident_sub
   have hj':=hj.sub hs (le_refl 3)
   have hQz (z:K) (hz:z∈A):eval (j z) Q=0:=by
    rw[←aeval_eq_eval]
    exact(mem_incident.mp hz).2 Q hP
   obtain⟨F,hf,hw',hs',hz,hv'⟩:=hj'.linear_law hQ (by omega) (by omega) hQz
   have hsep':pderiv 3 F∉P:=by rwa[hs']
   have hallow:Allowed (B.chart E) (pderiv 3 F) (1/(l:ℚ)):=by
    have hpos:=he.pos
    refine⟨l,1,hpos,B.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
    · rw[he.first,one_mul]
      exact(WeightCap.of_total hf).pd 3
    · rw[he.second,one_mul]
      exact(hw'.pd 3).mono (by decide)
    rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
   rw[←load_incident,add_div]
   apply discard_one hj'.inj hp hd hsep' hallow
   let S:=A.filter fun z=>eval (j z) (pderiv 3 F)≠0
   have hs'':S⊆A:=filter_subset _ _
   have hS:=hj'.sub hs'' (le_refl 3)
   have hon:=Stationary.fast_stream hS he hf hw' (by decide) (by decide)
    (fun _ h=>hv' _ (hs'' h)) (fun _ h=>(mem_filter.mp h).2)
    (fun _ _=>by rw[hz,map_zero])
   refine hon.mid_onPrime hr hn hl ?_ hp hd (fun _ h=>(mem_incident.mp (hs'' h)).2)
   simpa only[Motion.flow,eval_X,Stationary.fast] using hS.values
 have hallow:Allowed (B.chart E) H (2/(l:ℚ)):=by
  have hpos:=he.pos
  refine⟨l,2,hpos,B.power (a:=291) (b:=126) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first]
    exact(WeightCap.of_total ha).mono (by decide)
  · rw[he.second]
    exact hw.mono (by decide)
  rw[Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
 have hcut:=curve_cut (v:=fun _=>1) hj.inj hp hd hh hallow (fun z hz=>by
  apply Ideal.mem_sup_right
  rw[thick_one,aeval_eq_eval]
  exact hv z hz)
 refine cap_mono hcut (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hd.le))
 have hc:(1:ℚ)≤r.c:=by exact_mod_cast (he.pos.trans_le hl:1≤r.c)
 exact div_le_div_of_nonneg_right (by linarith:(2:ℚ)≤r.c+1) (by positivity)

end Aster71
end
end
