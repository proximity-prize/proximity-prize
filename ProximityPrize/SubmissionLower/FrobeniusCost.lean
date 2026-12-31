import ProximityPrize.SubmissionLower.FrobeniusWeighted
import ProximityPrize.SubmissionLower.FrobShift

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
variable{E L J:Type} [Field E][Field L][Algebra E L]
  {x:Fin 4→ L}{P:Ideal (MvPolynomial (Fin 4) E)}
  {T:Finset J}{y:J→Fin 4→E}{B:Box (Fin 4)}
  {s v l:ℕ}{c:ℚ}
variable{p a w m N fee j₀ u v₀:ℕ} [CharP E p]
 {F G:Pol E}{r:Fin 4→ℕ}
private theorem mono_gen(e:Fin 4 →₀ ℕ)(hd:e.degree≤u)
  (hw:Finsupp.weight Fin.val e≤v₀):monomial e (1:E)∈flat.frame E u v₀:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 rw[Finsupp.degree_eq_weight_one] at hd
 constructor
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hd
 · intro f hf
   exact(mem_singleton.mp (support_monomial_subset hf):f=e).symm ▸ hw

theorem low_prime_shift(hp₀:0<p){P:Ideal (MvPolynomial (Fin 4) E)}{r:Fin 4→ℕ}
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hm:∀e∈G.support, ∀i,e i%p=r i)
  (hdeg:∀e∈G.support,e.degree<(u+1)*p∧Finsupp.weight Fin.val e<Finsupp.weight Fin.val (Finsupp.equivFunOnFinite.symm r)+(v₀+1)*p)
  (hg:G∈P)(hp:P.IsPrime)(hx:∀i,MvPolynomial.X i∉P)
  (hz:∀F∈P, ∀z∈T,eval (y z) F=0):G=0:=by
 refine low_frame_shift (p:=p) (r:=Finsupp.equivFunOnFinite.symm r)
  hp₀ mono_gen ht hm hdeg ?_
 exact fun R he=>hz R (prime_cancel hg hp hx he)

private theorem x_frame(hu:1≤u)(hv:3≤v₀)(i:Fin 4):MvPolynomial.X i∈flat.frame E u v₀:=by
 rw[flat.mem_frame,flat_standard.first,flat_standard.second]
 constructor
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   exact hu
 · intro e he
   change e∈(monomial (Finsupp.single i 1) (1:E)).support at he
   rw[mem_singleton.mp (support_monomial_subset he),Finsupp.weight_single,one_smul]
   exact(Nat.le_of_lt_succ i.isLt).trans hv

theorem first_shift(hp₀:0<p)(hu:1≤u)(hv:3≤v₀)
  (ht:∀F∈flat.frame E u v₀,(∀z∈T,eval (y z) F=0)→F=0)
  (hp:P.IsPrime)(hz:∀F∈P, ∀z∈T,eval (y z) F=0)
  (hdeg:∀e∈F.support,(∀i,e i%p=r i)→e.degree<(u+1)*p∧Finsupp.weight Fin.val e<Finsupp.weight Fin.val (Finsupp.equivFunOnFinite.symm r)+(v₀+1)*p)
  (hfr:∃e∈F.support, ∀i,e i%p=r i):
  block p r F∉P:=by
 intro he
 have hsub (e:Fin 4 →₀ ℕ) (he:e∈(block p r F).support):
   e∈F.support∧ ∀i,e i%p=r i:=by
  rw[MvPolynomial.mem_support_iff,coeff_block] at he
  split at he
  · exact⟨MvPolynomial.mem_support_iff.mpr he,by assumption⟩
  exact(he rfl).elim
 have hx:∀i,MvPolynomial.X i∉P:=fun i hi=>
  MvPolynomial.X_ne_zero i (ht _ (x_frame hu hv i) (hz _ hi))
 have hb:=low_prime_shift (r:=r) hp₀ ht (fun e h=>(hsub e h).2)
  (fun e h=>hdeg e (hsub e h).1 (hsub e h).2) he hp hx hz
 obtain⟨e,hen,her⟩:=hfr
 have hc:=coeff_block p r F e
 rw[hb,if_pos her] at hc
 exact MvPolynomial.mem_support_iff.mp hen hc.symm



private theorem wt(r:Fin 4 →₀ ℕ):
  Finsupp.weight Fin.val r=r 1+2*r 2+3*r 3:=by
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four]
 simp[smul_eq_mul]
<;>ring

theorem order_price(hp:66<p)
  (hA:a<150*p)(hB:10*w<651*p)
  (prime:P.IsPrime)
  (sites:∀F∈P, ∀z∈T,eval (y z) F=0)
  (ht:∀F∈flat.frame E 149 64,(∀z∈T,eval (y z) F=0)→F=0)
  (hx:RingHom.ker (aeval x:Pol E →ₐ[E] L).toRingHom=P)
  (hzero:∀H:Pol E, ∀e:Fin 4 →₀ ℕ,
   (∀t∈H.support,t 2%p+t 3%p≤e 2%p+e 3%p) →
   MvPolynomial.map (algebraMap E L) H∈thick x (e 2%p+e 3%p+1) →
   aeval x (block p (fun i=>e i%p) H)=0)
  (lower:∀{G:Pol E}{j:ℕ},
   MvPolynomial.map (algebraMap E L) G∈thick x (j+p) →
   ∀{e:Fin 4 →₀ ℕ},e∈G.support→65*p≤Finsupp.weight Fin.val e →
   Finsupp.weight Fin.val e<66*p →
   ∃Q:Pol E,MvPolynomial.map (algebraMap E L) Q∈thick x j ∧
    (∃d∈Q.support, ∀i,d i%p=e i%p) ∧
    (∀d∈Q.support, ∃t∈G.support,d.degree≤t.degree ∧
     Finsupp.weight Fin.val d+p≤Finsupp.weight Fin.val t ∧
     ∀i,d i%p=t i%p))
  {j:ℕ}{e:Fin 4 →₀ ℕ}(hF:F∈atOrder E x a w j)
  (he:top23 p F e):j≤residuePrice p e:=by
 by_contra! hn
 have hp₀:0<p:=by omega
 have deg (t) (hh:t∈F.support):
   t.degree<150*p∧10*Finsupp.weight Fin.val t<651*p:=by
  obtain⟨hd,hw⟩:=gridBox_mem.mp (gridBox_frame.mp hF.1 hh)
  exact⟨hd.trans_lt hA,(Nat.mul_le_mul_left 10 hw).trans_lt hB⟩

 let r:=fun i=>e i%p
 have hcost:e 2%p+e 3%p+1≤j:=by
  unfold residuePrice at hn
  omega
 have hbase:block p r F∈P:=by
  rw[←hx,RingHom.mem_ker]
  exact hzero F e he.2 (thick_anti x hcost hF.2)
 have htall:∃t∈F.support,(∀i,t i%p=r i) ∧
   Finsupp.weight Fin.val (Finsupp.equivFunOnFinite.symm r)+65*p ≤
    Finsupp.weight Fin.val t:=by
  by_contra! no
  apply first_shift (r:=r) hp₀ (by decide:1≤149) (by decide:3≤64) ht
   prime sites _ ⟨e,he.1,fun _=>rfl⟩ hbase
  intro t hh ht'
  exact⟨(deg t hh).1,no t hh ht'⟩
 obtain⟨t,hm,hr,hhigh⟩:=htall
 have hsmall:10*(e 1%p+2*(e 2%p)+3*(e 3%p))<p:=by
  rw[wt] at hhigh
  change e 1%p+2*(e 2%p)+3*(e 3%p)+65*p ≤
   Finsupp.weight Fin.val t at hhigh
  have hw:=(deg t hm).2
  omega
 unfold residuePrice at hn
 rw[if_pos hsmall] at hn
 have hthick:=thick_anti x (show e 2%p+e 3%p+1+p≤j by omega) hF.2
 have hw:=(deg t hm).2
 obtain⟨Q,hQ,⟨f,hf,hf'⟩,hdeg⟩:=lower hthick hm (by omega) (by omega)

 have hq:block p r Q∈P:=by
  rw[←hx,RingHom.mem_ker]
  refine hzero Q e ?_ hQ
  intro d hd
  obtain⟨t',ht',_,_,hres⟩:=hdeg d hd
  rw[hres 2,hres 3]
  exact he.2 _ ht'
 apply first_block (r:=r) hp₀ (by decide:1≤149) (by decide:3≤64) ht
  prime sites _ ⟨f,hf,fun i=>(hf' i).trans (hr i)⟩ hq
 intro d hd
 obtain⟨t',ht',hl,hw',_⟩:=hdeg d hd
 have hq':=(deg t' ht').2
 refine⟨hl.trans_lt (deg t' ht').1,?_⟩
 change Finsupp.weight Fin.val d<65*p
 omega


end Aster71.Layers.Frob
end
#print axioms Aster71.Layers.Frob.order_price
