import ProximityPrize.SubmissionLower.Arc117
import ProximityPrize.SubmissionLower.SurfaceOrbit
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Layers Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E L J:Type} [Field E][Field L][Algebra E L][CharP E 2130706433]
 {P:Ideal (MvPolynomial Coord E)}{G:MvPolynomial Coord E}{x:Coord→ L}
 {B:Box Coord}{s v l j:ℕ}{c:ℚ}{T:Finset J}{y:J→ Coord→E}
private theorem thick_of_test(h:∀{G:MvPolynomial Coord E},
  Tariff B s v G 1300→(∀z∈T,G∈thick (y z) 1)→G∈P) (hs:Speeds B l s v)
  (hb:291≤ s)(hv:50≤v)
  (hx:RingHom.ker (aeval x:MvPolynomial Coord E →ₐ[E] L).toRingHom=P)
  (hg:G∈flat.frame E 144500 63000)(hj:j≤144500)
  (hT:∀z∈T,G∈thick (y z) j):
  MvPolynomial.map (algebraMap E L) G∈thick x j:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hg
 induction j generalizing G with
 | zero=>
  rw[in_thick]
  intro a ha
  omega
 | succ j ih=>
  have hgP:G∈P:=by
   refine h ?_
    (fun z hz=>thick_anti _ (by omega) (hT z hz))
   constructor
   · rw[hs.first];exact hg.1.mono (by omega)
   rw[hs.second];exact hg.2.mono (by omega)
  rw[in_thick]
  intro a ha
  by_cases hz:a=0
  · subst a
    have he:MvPolynomial.map (algebraMap E L) G∈thick x 1:=by
     rw[←hx,RingHom.mem_ker] at hgP
     rw[thick_one,aeval_eq_eval,MvPolynomial.eval_map]
     exact hgP
    exact in_thick.mp he 0 (by simp)
  obtain⟨i,hi⟩:=Finsupp.ne_iff.mp hz
  change a i≠0 at hi
  obtain⟨d,hd⟩:=lower_term (Nat.pos_of_ne_zero hi)
  have had:a.degree=d.degree+1:=by rw[hd,map_add,Finsupp.degree_single]
  have hm:MvPolynomial.map (algebraMap E L) (pderiv i G)∈thick x j:=
   ih ⟨(hg.1.pd i).mono (Nat.sub_le ..),(hg.2.pd i).mono (Nat.sub_le ..)⟩
    (by omega) (fun z hz=>partial_thick i (hT z hz))
  have hc:=in_thick.mp hm d (by omega)
  rw[←pderiv_map,←partial_around,coeff_pderiv,←hd] at hc
  have hn:(d i:L)+1≠0:=by
   have hi':=Finsupp.le_degree i d
   have hne:((d i+1:ℕ):E)≠0:=fun hzero=>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E 2130706433 _).mp hzero)
   have hh:=(map_ne_zero (algebraMap E L)).mpr hne
   rw[map_natCast,Nat.cast_add_one] at hh
   exact hh
  exact(mul_eq_zero.mp hc).resolve_right hn

theorem Heavy.thick_generic'{r:ℕ}(h:Heavy B P T y s v l c r)(hr:1300≤r)(hs:Speeds B l s v)
  (hb:291≤ s)(hv:50≤v)
  (hx:RingHom.ker (aeval x:MvPolynomial Coord E →ₐ[E] L).toRingHom=P)
  (hg:G∈flat.frame E 144500 63000)(hj:j≤144500)
  (hT:∀z∈T,G∈thick (y z) j):
  MvPolynomial.map (algebraMap E L) G∈thick x j:=by
 exact thick_of_test (fun {F} hg he=>h.contains hg (t:=1) (by decide) (by omega) he)
  hs hb hv hx hg hj hT

theorem Trace.thick_generic{T:Finset K}{y:K→ Coord→E}
  (h:Trace B P T y l s v 190000)(hs:Speeds B l s v)
  (hb:291≤ s)(hv:50≤v)
  (hx:RingHom.ker (aeval x:MvPolynomial Coord E →ₐ[E] L).toRingHom=P)
  (hg:G∈flat.frame E 144500 63000)(hj:j≤144500)
  (hT:∀z∈T,G∈thick (y z) j):
  MvPolynomial.map (algebraMap E L) G∈thick x j:=by
 exact thick_of_test (fun {F} hg he=>h.contains hg (t:=1) (by decide) (by omega) he)
  hs hb hv hx hg hj hT

end Aster71
end
