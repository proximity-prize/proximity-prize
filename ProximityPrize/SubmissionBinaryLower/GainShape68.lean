import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.TollShape68
set_option Elab.async false

set_option linter.all false
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.Pole48.Infinity68
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open Infinity51 hiding height index Rows height_sum card_bound index_mem Truncation tilt_index truncate raising label_clip check row_zero clipRaw
section
def height (e extra k:ℕ):ℕ:=
 if k≤10789 then 5500*e else ((97945+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
theorem height_sum (e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)≤(167093300+2200*extra)*e:=by
 have p: ∑k∈Finset.range 10790,height e extra k=10790*(5500*e):=by
  calc
   _ = ∑ _k∈Finset.range 10790,5500*e:=by
     refine Finset.sum_congr rfl fun k hk=>?_
     rw[Finset.mem_range] at hk
     simp[height,show k≤10789 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 10790 19590,(height e extra k:ℤ)) ≤
   ant e extra (19590:ℕ)-ant e extra (10790:ℕ):=by
  rw[←Finset.sum_Ico_sub (fun k:ℕ=> ant e extra k) (show 10790≤19590 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)≤(97945+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   ·simp[ze]
   omega
  have fit:5*k≤97945+extra:=by omega
  zify [fit] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[←Finset.sum_range_add_sum_Ico (height e extra) (show 10790≤19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
theorem card_bound (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)≤((167093300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,←mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (height_sum e extra)
theorem index_mem (e extra E H k a:ℕ)
  (lo:1048575*k≤ E)
  (nz:E< a+1048575*k)
  (even:(a+H*k)%2=0)
  (cap:a+1048575*k≤ E+11000*e)
  (tilt:10789< k→4*(a+1048575*k)≤4*E+(97945+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize tilt (by omega)
  omega
 ·unfold index
  simp only
  omega
end
section
omit [CharP K 2]
def Truncation (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<2200 → ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0 ∧
  C u*Q=h^(2200-L)*P+R∧P.natDegree≤10789+extra+4*L ∧
  Cap D B R∧B+(L+1)*e≤ u.natDegree+E+21789*e
theorem tilt_index (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (ep:0< e) (corner:Corner Q w (w+e) k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
  (tc:Truncation h Q (w+e) E e extra)
  (kb:k≤19589) (cap:a+(w+e)*k≤ E+21789*e):
  4*(a+w*k)≤4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21789*e-(a+(w+e)*k)
 have high:k*e≤19589*e:=Nat.mul_le_mul_right _ kb
 have eq:σ+(a+w*k)+k*e=E+21789*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have sum:k*e≤(10789+extra)*e+4*σ:=by
  by_cases big:2200*e≤σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have ll:L<2200:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  have em:L*e≤σ:=Nat.div_mul_le_self _ _
  have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
  have pw:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have hn':(h^(2200-L)).coeff 0≠0:=by
   rw[pw]
   exact pow_ne_zero _ hn
  have hd':((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[pw,natDegree_pow,hd]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have kk:=first_quotient _ _ Q _ u _ _ _ B _ _ corner hn' hd' (hc.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (kk.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 10789] at *
 omega
end
section
private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R∧P.natDegree≤ J+β*s+4*L∧Cap D B R
section
omit [CharP K 2]
private theorem emptyPart {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem sumPart {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I→ K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact emptyPart
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private theorem castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[← C_eq_natCast]
 apply Cap.const
 rw[← C_eq_natCast,natDegree_C]
private theorem castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[← C_eq_natCast,natDegree_C]
private theorem lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (gs:g.natDegree+j≤ J) (dd:δ.natDegree≤5+β) (ad:A.natDegree≤1+β)
  (hd:h.natDegree≤4) (js:j≤ s) (lj:l≤ j) (ll:l≤ L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree≤ J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree≤
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[castdeg,add_zero]
 refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
 have βb:=Nat.mul_le_mul_right β js
 zify [lj,ll] at gs βb ⊢
 linarith only[gs,βb]
private theorem highCost {W D B H U e s j l L:ℕ}
  (de:e≤ D-1) (js:j≤ s) (lj:l≤ j) (ll:L< l) (gb:B+j*(D-1)≤ W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H ≤
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem termPart {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:Shift f h D H e β)
  (hc:Cap D H h) (hd:h.natDegree≤4) (de:e≤ D-1) (js:j≤ s) (ls:L≤ s)
  (gs:g.natDegree+j≤ J) (gb:∀i,g.coeff i≠0→(g.coeff i).natDegree+D*i+j*(D-1)≤ W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,←t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[←pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply sumPart
 intro l hl
 have lj:l≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l≤ L
 ·refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[←pow_add,←pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 ·by_cases gz:g=0
  ·simp only[gz,mul_zero,zero_mul];exact emptyPart
  have ww:j*(D-1)≤ W:=by
   have c:=gb g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
   omega
  have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
   (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (castcap D (j.choose l)))).mul (hc.pow (s-j))
  exact z.mono (highCost de js lj (by omega) (by omega))
end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree≤4)
  (gw:wdeg (1048575+e) G≤ W+21789*e)
  (gt:totalDegree G≤10789):
  Truncation (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l
 let B:=W+21789*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2200 10789 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
  rw[resultant_deg1_char2,Finset.mul_sum]
  apply sumPart
  intro j hj
  by_cases nz:G.coeff j=0
  ·simp only[nz,zero_mul,mul_zero];exact emptyPart
  refine termPart t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (totalCap_coeff (totalDegree_le.mp gt) j nz) ?_
  intro i hi
  rw[mul_comm (1048575+e) i]
  exact (wdeg_le_iff _ _ _).mp gw j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p
 refine ⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e≤2200*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open B6402MissedFibres
section
omit [CharP K 2] in
theorem raising (G:K[X][X][X]) (W e:ℕ)
  (gw:wdeg 1048575 G≤ W+11000*e) (gt:totalDegree G≤10789):
  wdeg (1048575+e) G≤ W+21789*e:=by
 apply (wdeg_le_iff _ _ _).mpr
 intro l j a n
 have nz:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at nz
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
  (totalCap_coeff (totalDegree_le.mp gt) l k)
 have w:=(wdeg_le_iff _ _ _).mp gw l j a n
 have high:=Nat.mul_le_mul_right e d
 rw[add_mul] at high
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574≤ W+11000*e:=w
 clear * - base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,←add_mul 11000] at h
 convert h using 1
 ac_rfl
private theorem clip_abstract (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (lo:1048575*19589≤ W+2200*H) (ep:0< e)
  (p:Roof F H e β)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree≤19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)
  (fresh:Cap (1048575+e) (W+2200*H+21789*e) R)
  (tc:Truncation (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra bad
 obtain ⟨k,a,c,n,_⟩:=bad_corner R _ _ _ ep bad
 have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
 have cap:=old k c.nz
 have alt:=fresh k c.nz
 rw[c.deg] at cap alt
 have even:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 flow0
 have top:=tilt_index _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
 obtain ⟨j,eq⟩:=index_mem e (β*2200) (W+2200*H) H k a (by omega) n even cap (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,←c.deg,coeff_natDegree] at zz
 exact leadingCoeff_ne_zero.mpr c.nz zz
theorem label_clip (F G:K[X][X][X]) (W H e β:ℕ)
  (lo:1048575*19589≤ W+2200*H) (ep:0< e)
  (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 2200)
  (gw:wdeg 1048575 G≤ W+11000*e) (gt:totalDegree G≤10789)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree≤19589)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=raising G W e gw gt
 have fresh:Cap (1048575+e) (W+2200*H+21789*e) R:=by
  apply Cap.of_weight
  have d:=weightedSupportDegree_resultant_le F G (1048575+e) _ _ 1 2200 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[eq]
  omega
 obtain ⟨t⟩:=p.shift
 refine clip_abstract F R W H e β lo ep p old qd flow0 z fresh ?_
 rw[eq]
 exact truncate F G W H e β t p.hc p.hy w gt
end
section
def check (E H e β top:ℕ):Tri K →ₗ[K] (Rows e (β*2200) top→ K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree≤ top)
  (z:K) (k:Fin 19590) (j:Fin (height e (β*2200) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l≤ top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[spec_coeff,coeff_map,t,map_zero]
end
theorem clipRaw (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
  (lo:1048575*19589≤ W+2200*H) (m:many F H e β top)
  (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (gs:G.natDegree≤2200) (dg:contactDeriv G=0)
  (gw:wdeg 1048575 G≤ W+11000*e) (gt:totalDegree G≤10789)
  (Q:Tri K) (eq:Q=F.resultant G 1 2200)
  (qd:Q.natDegree≤19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree≤ top)
  (old:weightedSupportDegree Q 1048575≤ W+2200*H+11000*e)
  (test:check (W+2200*H) H e β top Q=0):
  weightedSupportDegree Q 1048575≤ W+2200*H:=by
 by_cases zero:e=0
 ·simpa only [zero,mul_zero,add_zero] using old
 obtain ⟨S,sz,g⟩:=m.resolve_left zero
 refine cap_global Q S _ _ _ sz zz ?_
 intro z hz
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=spec_cap Q z _ _ old
 have b:(specialize Q z).natDegree≤19589:=natDegree_map_le.trans qd
 have f:=spec_flow F G 2200 lf gs df dg (by decide) z
 rw[←eq] at f
 exact label_clip (evalZContact F z) (evalZContact G z) W H e β lo (by omega) (g z hz)
  (specialize Q z) (by rw[eq,spec_res])
  (B6402WitnessRootLoad.specialize_degree _ _ _ gw z) (spec_total G z _ gt) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48.Infinity68
end
section
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Infinity68
open Infinity51 (Ready)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
open B6402QuotientSpace
namespace FixedData
variable (p:FixedData F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem sweep68 [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K→ℕ) (h:ℕ)
  (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w) (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
  (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0)
  (ww:w=1048575) (ss:s=2200) (jj:J=10789)
  (lo:w*(J+4*s)≤ W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
  ∃A:Global K w (W+11000*e) s q T →ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b→ K),
   ∀u:Global K w (W+11000*e) s q T,totalDegree (source q T u)≤ J →
   F.resultant (source q T u) 1 s≠0→(F.resultant (source q T u) 1 s).natDegree≤ J+4*s →
   (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h) →
   A u=0→FixedPrize F (source q T u) x y k U S P t s d b∧Moved x S P t bonus F (source q T u) ∧
    weightedSupportDegree (F.resultant (source q T u) 1 s) w≤ W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
 let c:Tri K →ₗ[K] (Rows e (β*2200) (T+s*H)→ K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=stack_zero c (stack av at₁) Q tests
 obtain ⟨tv,tt⟩:=stack_zero av at₁ Q tx
 obtain ⟨dg,gs,gw,gz⟩:=source_bounds (show 0< w by omega) u
 have wt:=B6402RegularSystem.resultant_weight F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree≤ T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=by
  have old:weightedSupportDegree Q w≤ W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm]
   simpa only [one_mul] using weightedSupportDegree_resultant_le F G w WF (W+11000*e) 1 s fweight gw (by simpa using hwf)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact clipRaw F G W (WF-(1048575-1)) e β (T+2200*H) lo m lf df gs dg gw td Q rfl qd zz old tc
 refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 ·simp[hj]
 exact Nat.le_sub_of_add_le ((coeffWeight_le_of_ne Q w j hj).trans h)
end FixedData
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end
end UnitClearShape68

section UnitGainShape68
section
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Infinity68
open Infinity51 (Ready)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
theorem capture68
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R':Type} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ} {bonus:K'→ℕ} (hw:1<w) (hs:1≤ s) (hH:H≤ T)
  (x:I' ↪ K') (y:I'→K'[X]) (hy: ∀ i,(y i).natDegree≤ q)
  (k m b:I'→ℕ) (reg:R'→I') (br:R'→ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i∧br r=extra)
  (marks: ∀ i,b i≠0 → ∃ r,reg r=i∧br r=b i)
  (fc:KerDIdx w WF 1→K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (U:Finset I') (S:Finset K') (P₀:K'→ K'[X]) (t:K'[X])
  (p:FixedData F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h≤ resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=10789)
  (lo:w*(J+4*s)≤ W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤ Fintype.card R'*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q w+2*extra*R₀.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,(k i=0→Tangent47.fibre F (x i) (y i) 1≠0)→bill (k i) (m i) s d d1 (i∈U)≤ lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) ∧
   ∀ z ∉ E,z∈S → ∀ (Az:Finset I'),(P₀ z).natDegree≤ w→evalContact (evalZContact F z) (P₀ z)=0 →
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z) →
    (∀i,k i=0→i∈Az→(Tangent47.fibre F (x i) (y i) 1).eval z≠0) →
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z →
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨e,law⟩:=p.sweep68 w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,_,ez⟩:=B6407MixedTotal.interpolate47 hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty→I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) e hae
 have deg:=B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
 refine cleared51 (W:=W) hw hs x y reg R₀ extra k m b br cover marks
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.Pole48
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion68
open Pole48.Infinity68
section
def tester51 (q H e β:ℕ):ℤ:=
 (167093300+4840000*(β:ℤ))*e*(470000000*q+2200*H+1)
def taper51 (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(470000000*q+2200*H+1)
def margin51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 gate2ExactMargin q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*taper51 q H M dt β-tester51 q H e β
def Pressure51 (t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 31539876000000+121346492*n₃+(if 2≤o then 9805747159+565235863*d else 5453247159*o+542499863*d) <
 100000000*t+129726556*n₀+125922957*n₁+513058680*L+230893104*M+190563209*dt+91946*B+
  (if β=0 then 226998501*e+15568551*dt+41550565*M else 204274803*e)
theorem interpolate51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q≤ H) (hi:H≤42*q)
  (p0:0 < margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold margin51 gate2ExactMargin taper51 tester51 gate2GroupedCost gate2LocalCost slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β≤0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0≤(H:ℤ)-5*q:=by omega
 have h2:0≤42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q∨0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem ep51_1_5
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
  0 < margin51 1 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
theorem ep51_1_42
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
  0 < margin51 1 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
end
section
theorem ep51_2_5
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
  0 < margin51 2 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
theorem ep51_2_42
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
  0 < margin51 2 (7200*A48-1+382*(nᵣ:ℤ)+5580*L+1400*n₃+12322*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
  norm_num[Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot,graphBill,
   local_0_2200.1,local_0_2200.2,
   local_0_2199.1,local_0_2199.2,
   local_4569_2200.1,local_4569_2200.2,
   local_4568_2199.1,local_4568_2199.2,
   local_4567_2199.1,local_4567_2199.2,
   local_4765_2200.1,local_4765_2200.2,
   local_4763_2199.1,local_4763_2199.2,
   local_5669_2200.1,local_5669_2200.2,
   local_5666_2199.1,local_5666_2199.2,nr] at pass ⊢<;>split_ifs at pass ⊢ <;>omega
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 10789 (470000000*q+2200*mixed q f.F) 6390 9761):ℤ)
   + taper51 q (mixed q f.F) U.card t.natDegree β ≤
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem positive51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β≤1)
  (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F)
  (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< margin51 q ((gate2Weight f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((gate2Weight f U L+8800*dt+B:ℕ):ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
   1400*(count f.k 3:ℤ)+12322*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold gate2Weight A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply interpolate51 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 ·rcases hq with rfl|rfl
  ·exact ep51_1_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact ep51_2_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 ·rcases hq with rfl|rfl
  ·exact ep51_1_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  ·exact ep51_2_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end Motion68
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
end UnitGainShape68
