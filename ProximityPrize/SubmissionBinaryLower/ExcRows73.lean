import ProximityPrize.SubmissionBinaryLower.TollShape68
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7
theorem OdW (F G:Wa (Polynomial K)) (S:Finset K) (W H e β:ℕ)
  (r:A8R F S H e β)
  (gs:G.natDegree<=1860) (gw:AAE 1048575 G<=W+9300*e)
  (wc:Vi (F.resultant G 1 1860) 1048575<=W+1860*H)
  (z:K) (hz:z∈S) (P:K[X]) (pd:P.natDegree<=1048575)
  (onF:ABm (ZG F z) P=0):
  (ABm (ZG G z) P).natDegree<=W:=by
 by_cases zero:e=0
 .rw[zero,mul_zero,add_zero] at gw
  exact uy6 _ _ (by decide) _ _ pd
   (urK.uzR _ _ _ gw z)
 have ep:0<e:=by omega
 have p:=r z hz ep
 have c:=GVS _ z _ _ wc
 rw[Cp1] at c
 have d:=IeC _ _ _ _ pd c
 obtain ⟨hn,hd⟩:=LIY _ _ _ _ _ pd ep p.hn p.hd p.hc
 by_cases n:ABm (ZG G z) P=0
 .rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ZG F z) (ZG G z) P 1860 p.slope (natDegree_map_le.trans gs) onF,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
section UnitClearShape68
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.u3ZH
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ulB hiding height index Rows FDv Epo FEk DZT FER truncate FG2 FDy check row_zero FGc
section
def height (e extra k:ℕ):ℕ:=
 if k<=12149 then 4650*e else ((97945+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 19590,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(97949+extra)-5*(k-1))*k*e
theorem FDv (e extra:ℕ):
  2*(∑k∈Finset.range 19590,height e extra k)<=(147593790+1860*extra)*e:=by
 have p:∑k∈Finset.range 12150,height e extra k=12150*(4650*e):=by
  calc
   _=∑ _k∈Finset.range 12150,4650*e:=by
     refine Finset.sum_congr rfl fun k hk=>?_
     rw[Finset.mem_range] at hk
     simp[height,show k<=12149 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 12150 19590,(height e extra k:ℤ))<=
   ant e extra (19590:ℕ)-ant e extra (12150:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 12150<=19590 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)<=(97945+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   .simp[ze]
   omega
  have SP:5*k<=97945+extra:=by omega
  zify [SP] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 12150<=19590 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
theorem Epo (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((147593790+1860*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (FDv e extra)
theorem FEk (e extra E H k a:ℕ)
  (lo:1048575*k<=E)
  (nz:E<a+1048575*k)
  (even:(a+H*k)%2=0)
  (Kw:a+1048575*k<=E+9300*e)
  (Aap:12149<k->4*(a+1048575*k)<=4*E+(97945+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 .unfold height
  split
  .omega
  specialize Aap (by omega)
  omega
 .unfold index
  simp only
  omega
end
section
omit [CharP K 2]
def DZT (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<1860 ->∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0/\
  C u*Q=h^(1860-L)*P+R/\P.natDegree<=12149+extra+4*L/\
  Cap D B R/\B+(L+1)*e<=u.natDegree+E+21449*e
theorem FER (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (ep:0<e) (A0z:Fn5 Q w (w+e) k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
  (tc:DZT h Q (w+e) E e extra)
  (kb:k<=19589) (Kw:a+(w+e)*k<=E+21449*e):
  4*(a+w*k)<=4*E+(97945+extra-5*k)*e:=by
 let σ:=E+21449*e-(a+(w+e)*k)
 have high:k*e<=19589*e:=Nat.mul_le_mul_right _ kb
 have eq:σ+(a+w*k)+k*e=E+21449*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at Kw ⊢
  omega
 have sum:k*e<=(12149+extra)*e+4*σ:=by
  by_cases Qm:1860*e<=σ
  .rw[add_mul]
   omega
  let L:=σ/e
  have ll:L<1860:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  have em:L*e<=σ:=Nat.div_mul_le_self _ _
  have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
  have pw:(h^(1860-L)).coeff 0=(h.coeff 0)^(1860-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have hn':(h^(1860-L)).coeff 0≠0:=by
   rw[pw]
   exact pow_ne_zero _ hn
  have hd':((h^(1860-L)).coeff 0).natDegree=(1860-L)*H:=by
   rw[pw,natDegree_pow,hd]
  have b:B<u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have kk:=Jsz _ _ Q _ u _ _ _ B _ _ A0z hn' hd' (hc.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (kk.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 97945,add_mul 12149] at*
 omega
end
section
private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<=J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private theorem Dzm {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem ErA {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I->K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact Dzm
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private theorem GWG (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<-C_eq_natCast]
 apply Cap.const
 rw[<-C_eq_natCast,natDegree_C]
private theorem GWH (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<-C_eq_natCast,natDegree_C]
private theorem FEo {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (gs:g.natDegree+j<=J) (dd:δ.natDegree<=5+β) (ad:A.natDegree<=1+β)
  (hd:h.natDegree<=4) (js:j<=s) (lj:l<=j) (ll:l<=L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<=J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[GWH,add_zero]
 refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
 have βb:=Nat.mul_le_mul_right β js
 zify [lj,ll] at gs βb ⊢
 linarith only[gs,βb]
private theorem GU7 {W D B H U e s j l L:ℕ}
  (de:e<=D-1) (js:j<=s) (lj:l<=j) (ll:L<l) (gb:B+j*(D-1)<=W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H<=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem GVV {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:Shift f h D H e β)
  (hc:Cap D H h) (hd:h.natDegree<=4) (de:e<=D-1) (js:j<=s) (ls:L<=s)
  (gs:g.natDegree+j<=J) (gb:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<=W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply ErA
 intro l hl
 have lj:l<=j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l<=L
 .refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    FEo gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 .by_cases gz:g=0
  .simp only[gz,mul_zero,zero_mul];exact Dzm
  have ww:j*(D-1)<=W:=by
   have c:=gb g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
   omega
  have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
   (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (GWG D (j.choose l)))).mul (hc.pow (s-j))
  exact z.mono (GU7 de js lj (by omega) (by omega))
end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree<=4)
  (gw:AAE (1048575+e) G<=W+21449*e)
  (gt:totalDegree G<=12149):
  DZT (F.coeff 1) (F.resultant G 1 1860) (1048575+e) (W+1860*H) e (β*1860):=by
 intro L l
 let B:=W+21449*e+1860*H+1860*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 1860 12149 B β L
   (C (t.u^1860)*(F.resultant G 1 1860)):=by
  rw[unr,Finset.mul_sum]
  apply ErA
  intro j hj
  by_cases nz:G.coeff j=0
  .simp only[nz,zero_mul,mul_zero];exact Dzm
  refine GVV t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (u5n (upw.mp gt) j nz) ?_
  intro i hi
  rw[mul_comm (1048575+e) i]
  exact (ug4 _ _ _).mp gw j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p
 refine ⟨t.u^1860,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=1860*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
omit [CharP K 2] in
theorem FG2 (G:K[X][X][X]) (W e:ℕ)
  (gw:AAE 1048575 G<=W+9300*e) (gt:totalDegree G<=12149):
  AAE (1048575+e) G<=W+21449*e:=by
 apply (ug4 _ _ _).mpr
 intro l j a n
 have nz:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at nz
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
  (u5n (upw.mp gt) l k)
 have w:=(ug4 _ _ _).mp gw l j a n
 have high:=Nat.mul_le_mul_right e d
 rw[add_mul] at high
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574<=W+9300*e:=w
 clear * - base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,<-add_mul 9300] at h
 convert h using 1
 ac_rfl
private theorem HC4 (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (lo:1048575*19589<=W+1860*H) (ep:0<e)
  (p:D4D F H e β)
  (yL:Cap 1048575 (W+1860*H+9300*e) R)
  (qd:R.natDegree<=19589)
  (Dbj:A1y (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0)
  (AP9:Cap (1048575+e) (W+1860*H+21449*e) R)
  (tc:DZT (F.coeff 1) R (1048575+e) (W+1860*H) e (β*1860)):
  Cap 1048575 (W+1860*H) R:=by
 by_contra KG
 obtain ⟨k,a,c,n,_⟩:=Ibk R _ _ _ ep KG
 have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
 have Kw:=yL k c.nz
 have alt:=AP9 k c.nz
 rw[c.deg] at Kw alt
 have even:=AE6 _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 Dbj
 have top:=FER _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
 obtain ⟨j,eq⟩:=FEk e (β*1860) (W+1860*H) H k a (by omega) n even Kw (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+1860*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at zz
 exact leadingCoeff_ne_zero.mpr c.nz zz
theorem FDy (F G:K[X][X][X]) (W H e β:ℕ)
  (lo:1048575*19589<=W+1860*H) (ep:0<e)
  (p:D4D F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 1860)
  (gw:AAE 1048575 G<=W+9300*e) (gt:totalDegree G<=12149)
  (yL:Cap 1048575 (W+1860*H+9300*e) R)
  (qd:R.natDegree<=19589)
  (Dbj:A1y (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 19590,∀j:Fin (height e (β*1860) k),(R.coeff k).coeff
   (index (W+1860*H) H k j)=0):
  Cap 1048575 (W+1860*H) R:=by
 have w:=FG2 G W e gw gt
 have AP9:Cap (1048575+e) (W+1860*H+21449*e) R:=by
  apply Cap.HTi
  have d:=uu4 F G (1048575+e) _ _ 1 1860 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[eq]
  omega
 obtain ⟨t⟩:=p.shift
 refine HC4 F R W H e β lo ep p yL qd Dbj z AP9 ?_
 rw[eq]
 exact truncate F G W H e β t p.hc p.hy w gt
end
section
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*1860) top->K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (z:K) (k:Fin 19590) (j:Fin (height e (β*1860) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<=top
  .exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[C58,coeff_map,t,map_zero]
end
theorem FGc (F G:Wa (Polynomial K)) (W H e β top:ℕ)
  (lo:1048575*19589<=W+1860*H) (m:many F H e β top)
  (lf:F.natDegree<=1) (df:ADM F=0)
  (gs:G.natDegree<=1860) (dg:ADM G=0)
  (gw:AAE 1048575 G<=W+9300*e) (gt:totalDegree G<=12149)
  (Q:Tri K) (eq:Q=F.resultant G 1 1860)
  (qd:Q.natDegree<=19589)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<=top)
  (yL:Vi Q 1048575<=W+1860*H+9300*e)
  (test:check (W+1860*H) H e β top Q=0):
  Vi Q 1048575<=W+1860*H:=by
 by_cases zero:e=0
 .simpa only [zero,mul_zero,add_zero] using yL
 obtain ⟨S,sz,g⟩:=m.resolve_left zero
 refine Ibm Q S _ _ _ sz zz ?_
 intro z hz
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=GVS Q z _ _ yL
 have b:(specialize Q z).natDegree<=19589:=natDegree_map_le.trans qd
 have f:=GTv F G 1860 lf gs df dg (by decide) z
 rw[<-eq] at f
 exact FDy (ZG F z) (ZG G z) W H e β lo (by omega) (g z hz)
  (specialize Q z) (by rw[eq,Cp1])
  (urK.uzR _ _ _ gw z) (IcU G z _ gt) c b f t
end
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.u3ZH
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3ZH
open ulB (A8R)
open Polynomial ubi ubw ucq
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:Wa (Polynomial K)} {x:ι↪K} {y:ι->K[X]} {k:ι->ℕ} {U:Finset ι}
  {S:Finset K} {P:K->K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace Bcg
variable (p:Bcg F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem PfD [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (AB3:K->ℕ) (h:ℕ)
  (R:Finset ι) (YU:Brk E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h AB3)
  (hw:1<w) (lf:F.natDegree<=1) (df:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (hy:∀i,(y i).natDegree<=q) (hf:UT q F<=H)
  (vK:T+s*H+H<Fintype.card K) (tr:t.natDegree<Fintype.card K)
  (size:T+s*H+(J+4*s)*H<S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  (ww:w=1048575) (ss:s=1860) (jj:J=12149)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:A8R F S (WF-(w-1)) e β):
  ∃A:Ajn K w (W+9300*e) s q T→ₗ[K] (Rows e (β*1860) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b->K),
   ∀u:Ajn K w (W+9300*e) s q T,totalDegree (source q T u)<=J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<=J+4*s ->
   (∀i∈R,Asn (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->EGd F (source q T u) x y k U S P t s d b/\EZK x S P t AB3 F (source q T u)/\
    Vi (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=YU
 obtain ⟨CjF,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf vK tr size qh sj even
 let c:Tri K→ₗ[K] (Rows e (β*1860) (T+s*H)->K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av CjF)).comp (raw F w (W+9300*e) s q T),?_⟩
 intro u td qn qd ord Acf
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=EV7 c (stack av CjF) Q Acf
 obtain ⟨tv,tt⟩:=EV7 av CjF Q tx
 obtain ⟨dg,gs,gw,gz⟩:=unI (show 0<w by omega) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:Vi Q w<=W+s*(WF-(w-1)):=by
  have yL:Vi Q w<=W+s*(WF-(w-1))+9300*e:=by
   rw[add_right_comm]
   simpa only [one_mul] using uu4 F G w WF (W+9300*e) 1 s A5d gw (by simpa using hwf)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact FGc F G W (WF-(1048575-1)) e β (T+1860*H) lo m lf df gs dg gw td Q rfl qd zz yL tc
 refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 .simp[hj]
 exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans h)
end Bcg
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end UnitClearShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Fixed
theorem LqZ (f:ℕ->ℕ) (n k r a:ℕ) (size:8*n+k=7425) (bound:∀j∈Finset.range 19590,f j<=3720)
  (start:∀i<12165,f i=0)
  (mid:∀i<8*n,f (12165+i)=r*(i/8+1))
  (last:∀i<k,f (12165+(8*n+i))=a):
  (∑i∈Finset.range 19590,(3720-f i))+r*(4*n*(n+1))+k*a=19590*3720:=by
 have eq:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=12165+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 12165) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  .rw[<-Jsw,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _=∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _=∑_∈Finset.range 19590,(3720:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem LqX (d l:ℕ) (le:l<=d):
  Fintype.card (uru 1860 12149 d l)=56309640*(d-l)+53146584*l:=by
 have lo:(∑i∈Finset.range 19590,(3720-Bnn 1860 12149 i))=56309640:=by
  have:=LqZ (Bnn 1860 12149) 743 1481 5 3720 (by decide)
   (by intros;unfold Bnn Bjz;omega)
   (by intros;unfold Bnn Bjz;omega) (by intros;unfold Bnn Bjz;omega)
   (by intros;unfold Bnn Bjz;omega)
  exact (show ∀u:ℕ,u+5*(4*743*(743+1))+1481*3720=19590*3720→u=56309640 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 19590,(3720-Bna 1860 12149 i))=53146584:=by
  have:=LqZ (Bna 1860 12149) 531 3177 7 3720 (by decide)
   (by intros;unfold Bna Bjz;omega)
   (by intros;unfold Bna Bjz;omega) (by intros;unfold Bna Bjz;omega)
   (by intros;unfold Bna Bjz;omega)
  exact (show ∀u:ℕ,u+7*(4*531*(531+1))+3177*3720=19590*3720→u=53146584 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*1860*d-u6i 1860 12149 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-lo,<-hi,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:Bnn 1860 12149 i<=Bna 1860 12149 i/\Bna 1860 12149 i<=3720:=by
  unfold Bnn Bna Bjz;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*1860=3720 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem PfC (d:ℕ):Fintype.card (Cx7 1860 12149 d)=57490164*d:=by
 unfold Cx7
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*1860-urf 1860 12149 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (12150+(6324+(3+1113))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 12150,f k)=12150*3720:=by
  calc
   _=∑_∈Finset.range 12150,3720:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have Mo5:(∑k∈Finset.range 3,f (12150+(6324+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1113,f (12150+(6324+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f urf uwe;omega
 have ADd:(∑k∈Finset.range 6324,(f (12150+k)+(k+1)/2+(k+1-1876)/8))=6324*3720:=by
  calc
   _=∑_∈Finset.range 6324,3720:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 6324,(k+1-1876)/8)+3*556=4*556*556:=by
  rw[show 6324=1876+8*556 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 1876)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,1876+k+1-1876=k+1 by intro k;omega]
  exact Js0 556
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at ADd
 have tt:(∑k∈Finset.range 6324,(k+1)/2)=3162*3162:=Im5 3162
 omega
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitCountShape68
section ProofsExcRows73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQl
section
def height (d k:ℕ):ℕ:=
 if k<608 then
  (24510000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else if k<2768 then
  (24441000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else if k<10776 then
  (24341000000+260114800*d+210000000-1048575*k-2049000*(15776-k))/2+1
 else
  (24450000000+260114800*d+210000000-1048575*k-2094152*(15776-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,charge d k<=167755737234579688+10677306110625000*(d:ℤ):=by
 have z:∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24450000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24341000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t1:=chunk d 4600 8800 5 (-23000) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 10776 0 21000 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 22337 q (height d)
theorem X7 (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(335511474469159376+21354612221250000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji (d k:ℕ):ℤ:=(8880-free 2200 1776 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8880-free 2200 1776 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,uji d k<=261767340569978260+19736829523224000*(d:ℤ):=by
 have z:∑ k∈Finset.range 1696,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8880-free 2200 1776 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=24450000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24441000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24341000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t0:=uoq d 1696 2768 5 (-8480) 1000425 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uoq d 2768 8800 5 (-8480) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uoq d 8800 10776 0 35520 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uoq d 10776 15776 0 35520 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uoq d 15776 22338 0 35520 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 1696<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev utV (q d:ℕ):=rows 2200 1776 22337 q (height d)
theorem u8F (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(523534681139956520+39473659046448000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 22338,(8880-free 2200 1776 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
end
section
def uop (d k:ℕ):ℤ:=(10240-free 2200 2048 k:ℕ)*(height d k:ℤ)
theorem uxu (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(10240-free 2200 2048 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uop d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uop
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem JsM (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 22338,uop d k<=289377365014559040+23484079748096000*(d:ℤ):=by
 have z:∑ k∈Finset.range 608,uop d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:10240-free 2200 2048 k=0:=by unfold free;omega
  simp[uop,e]
 let e:ℤ:=24450000002+260114800*(d:ℤ)+210000000
 let f:ℤ:=e-2094152*15776
 let g0:ℤ:=24441000002+260114800*(d:ℤ)+210000000-2049000*15776
 let g:ℤ:=24341000002+260114800*(d:ℤ)+210000000-2049000*15776
 have t0:=uxu d 608 2768 5 (-3040) 1000425 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uxu d 2768 8800 5 (-3040) 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uxu d 8800 10776 0 40960 1000425 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uxu d 10776 15776 0 40960 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uxu d 15776 22338 0 40960 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uop d) (show 15776<=22338 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 10776<=15776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 8800<=10776 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 2768<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uop d) (show 608<=2768 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev u6B (q d:ℕ):=rows 2200 2048 22337 q (height d)
theorem Jqt (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (u6B q d)<=q*(578754730029118080+46968159496192000*(d:ℤ)):=by
 have E:Fintype.card (u6B q d)=(∑ k∈Finset.range 22338,(10240-free 2200 2048 k)*height d k)*q:=by
  unfold u6B rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (JsM d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uop at h
 linarith only[h]
def ue2 (ABI:Bool) (d:ℕ):ℕ:=
 if d=0 then 0 else if ABI then (660427630*d+555046127)/555046128 else d
def ufI (ABI:Bool):ℕ:=if ABI then 2048 else 1776
end
section
theorem u1q (ABI:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI ABI) 22337 q (height (d+1)))<=
   q*(626239996725310080+39473659046448000*(ue2 ABI d:ℤ)):=by
 cases ABI
 .apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 .apply (Jqt q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true,if_neg (show d≠0 by omega)]
  omega
private theorem ups (x a b u m W C:ℕ) (ax:a<=x) (xb:x<=b)
  (ha:a*m+W<=C+a*u) (hb:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 .have hh:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 .have hh:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem u7L (a:ℕ) (al:a<=2048) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=10664) (nz:A≠0) (ad:A.natDegree<=375730)
  (sz:100000000000<=g.S.card) (vK:1000000000000000<=Fintype.card K)
  (hd:W+15130*2097152<=25559700000+15130*U.card)
  (hm:W+7000*2097152<=24754500000+7000*U.card)
  (low:1940000<=U.card) (hiU:U.card<=2097152) (wc:W<=24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:Wa (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:ADM F=0)
  (pa:g.CxI A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  Brk (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.FIJ 260114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 .omega
 .intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k<=15776 by omega) hiU
  unfold height
  split_ifs<;>omega
 .have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have LRh:=Nat.mul_le_mul_left (15776-k) low
 have LXh:(15776-k)*U.card<=(15738-k)*U.card+38*U.card:=by
  have t:=Nat.mul_le_mul_right U.card (show 15776-k<=15738-k+38 by omega)
  rw [Nat.add_mul] at t
  exact t
 unfold height
 split
 .have e:=ups (15776-k) 5000 15776 U.card 2049000 (W+38*U.card) 24976000000
   (by omega) (by omega) (by linarith only[hm,wc]) (by linarith only[hd,low])
  rw[mul_comm _ 2049000] at e
  omega
 split
 .have e:=ups (15776-k) 5000 15168 U.card 2049000 (W+38*U.card) 24910000000
   (by omega) (by omega) (by linarith only[hm,wc]) (by linarith only[hd])
  rw[mul_comm _ 2049000] at e
  omega
 split
 .have e:=ups (15776-k) 5000 13008 U.card 2049000 (W+38*U.card) 24800000000
   (by omega) (by omega) (by linarith only[hm,wc]) (by linarith only[hm,hd])
  rw[mul_comm _ 2049000] at e
  omega
 .have e:=ups (15776-k) 0 5000 U.card 2094152 (W+38*U.card) 24719000000
   (by omega) (by omega) (by linarith only[wc,hiU]) (by linarith only[hm,wc])
  rw[mul_comm _ 2094152] at e
  omega
end
end uAQl
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace uAQk
section
def height (d k:ℕ):ℕ:=
 (22500000000+260114800*d-1048575*k-1991711*(14432-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 1860 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 1860 1050 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=134805588212167250+9729577836825000*(d:ℤ):=by
 have z:∑ k∈Finset.range 3240,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 1860 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have t1:=chunk d 3240 7440 5 (-16200) 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t2:=chunk d 7440 14432 0 21000 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t3:=chunk d 14432 19590 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 3240<=7440 by decide),z]
 unfold ant at t1 t2 t3
 dsimp[e,f] at t1 t2 t3
 linarith only[t1,t2,t3]
end
section
abbrev Rows (q d:ℕ):=rows 1860 1050 19589 q (height d)
theorem X7 (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(269611176424334500+19459155673650000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5250-free 1860 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji (d k:ℕ):ℤ:=(8210-free 1860 1642 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 1860 1642 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<=d):
  ∑ k∈Finset.range 19590,uji d k<=198111846601918370+16479447648609000*(d:ℤ):=by
 have z:∑ k∈Finset.range 872,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8210-free 1860 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=22500000002+260114800*(d:ℤ)
 let f:ℤ:=e-1991711*14432
 have t1:=uoq d 872 7440 5 (-4360) 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t2:=uoq d 7440 14432 0 32840 943136 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,f,e];omega)
 have t3:=uoq d 14432 19590 0 32840 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 14432<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 7440<=14432 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 872<=7440 by decide),z]
 unfold ant at t1 t2 t3
 dsimp[e,f] at t1 t2 t3
 linarith only[t1,t2,t3]
end
section
abbrev utV (q d:ℕ):=rows 1860 1642 19589 q (height d)
theorem u8F (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(396223693203836740+32958895297218000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 1860 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2 (ABI:Bool) (d:ℕ):ℕ:=
 if ABI then d else if d=0 then 0 else d
def ufI (ABI:Bool):ℕ:=if ABI then 1050 else 1642
end
section
theorem u1q (ABI:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 1860 (ufI ABI) 19589 q (height (d+1)))<=
   q*(429182588501054740+32958895297218000*(ue2 ABI d:ℤ)):=by
 cases ABI
 .apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 .apply (X7 q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
theorem u7L (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι->K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<=q)
  (lo:36<=d) (hi:d<=10664) (nz:A≠0) (ad:A.natDegree<=375730)
  (sz:100000000000<=g.S.card) (vK:1000000000000000<=Fintype.card K)
  (low:1985101<=U.card) (hiU:U.card<=2097152) (wc:W<=22450000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=14432)
  (F:Wa (Polynomial K)) (P:K->K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:ADM F=0)
  (pa:g.CxI A F x P t a B)
  (top:ℕ) (tt:top<=260092400*q):
  Brk (rows 1860 a 19589 q (height (d+1))) F x y U g.S P t 1860 j w W top h B:=by
 subst j w h
 refine g.FIJ 260114800 1860 a 19589 1048575 W top 14432 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 .omega
 .intro k hk
  have hc:=Nat.mul_le_mul (show 14432-k<=14432 by omega) hiU
  unfold height
  omega
 .have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (14432-k) low
 have hd:1048575*k<=22500000000:=by omega
 rw[mul_comm _ 1985101] at n
 unfold height
 omega
end
end uAQk
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end ProofsExcRows73
section ProofsExcCapture73
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial udC ueF ubw
variable {K:Type} [Field K] [CharP K 2]
private theorem IBf (n:ℕ) (h:n<=5):
  Bounds ((Polynomial.X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (Polynomial.X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem MpP {A:Type*} [Fintype A] {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (total:totalDegree F=5)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀ i,yN (F.coeff 1) (x (KG i))=0)
  (extra:Ajn K w W s q T→ₗ[K] (A->K))
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+Fintype.card A+
    Fintype.card (AMF w (W-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w W s q T J)+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u))/\extra u=0:=by
 classical
 let U:=AMF w W s q T J->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=ud7 B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.equations F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K s JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod (BDt.prod (extra.comp BAt)))
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (udH.extend w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K)×((ud2 B s JB T H AWH->K)×(A->K))))+
    Module.finrank K (AMF w (W-AAE w F) (s-1) q (T-UT q F)
     (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 have sz':Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)->K)×((ud2 B s JB T H AWH->K)×(A->K))))+
    Module.finrank K (AMF w (W-AAE w F) (s-F.natDegree) q (T-UT q F)
     (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=F9k rows out
  (GRs F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=IDI F w W s q T J hw0 ADE (by omega) inv Ai0 u notBad
 refine ⟨U',v,slope ▸ proper,u5o hw0 u,?_,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GTI F (x (reg i)) (y (reg i)) (AJg (reg i)) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=
   (GBc hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl hJB le_rfl
  exact ug8.GBQ (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 .exact congrArg (fun p=>p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.udj
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem RWG {w W WF s q T H J d d1 e β:ℕ} {AB3:K->ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (ex:E->I)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i) \/(∃ j:E,ex j=i/\depth=b i))
  (K2:∀j:E,k (ex j)=2)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (LJh:AAE w F<=WF) (MC4:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:AEG K)^3*L j)
  (CWg:∀j:E,BW5 (localized (x (ex j)) (y (ex j)) fc)
    ((X:AEG K)^3) (L j) depth (A4t (x (ex j)) (y (ex j)) u))
  (U:Finset I) (S:Finset K) (lN:K->K[X]) (t:K[X])
  (p:Bcg F x y k U S lN t H)
  (ww:w=1048575) (ss:s=2200) (r:A8R F S (WF-(w-1)) e β)
  (ZI:(∀i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s)) ->
    EGd F (source q T u) x y k U S lN t s d d1/\EZK x S lN t AB3 F (source q T u)/\
    Vi (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.AQS F (x i) (y i) 1≠0)->AAO (k i) (m i) s d d1 (i∈U)<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,z∈S ->∀ (AGy:Finset I),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈AGy↔(lN z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈AGy->(uht.AQS F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈AGy then 2*A6W (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q' z (lN z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 obtain ⟨fp,mv,wc⟩:=ZI BSt
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using BSt (reg r)
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have CWo (r:R):A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))):=by
  have h:=ord (reg r)
  rw[AsU r] at h
  simpa only [und.top F _ _ Uu.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv Uu.le
 obtain ⟨AkO,count,safe⟩:=u1O.AkO F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.GBb F _ _ (AsA r) (CWo r))
 have BCL (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have XC:AkO.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=CRK x AZg depth Q proper loc
 have ln:=Dn2 x AZg depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at AjB
  rw[eq,natDegree_mul ln qn] at AjB
  omega
 have weight:Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1)):=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,FW5,add_comm] at h
  exact h
 refine ⟨Q',AkO,qn,qp,XC,u8K Q _ Q' proper eq _ BCL,weight,?_,?_⟩
 .intro i fhn
  have hr:=GBe x AZg depth i (y i) Q Q' qn eq
  have ho:AAO (k i) (m i) s d d1 (i∈U)<=YJ Q (x i) (y i):=by
   apply (CRI proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (BSt i)
  omega
 .intro z hz zS AGy pd onF agree Bri load
  let P:=lN z
  let n (i:I):=if i∈AGy then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣ABm (ZG G z) P:=by
   by_cases h:i∈AGy
   .rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.A6W (x i) (y i) z P fc (decode (width q T) u)
     (Ayv (decode (A4u q (T-H)) (v i))) (m i) (ABd i) (heq ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   .simp[b0]
   have hh:¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   rcases Ya i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depth=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.GBT (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depth (L j) (BTn j) (CWg j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.GBd F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (CWo r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(ABm (ZG G z) P).natDegree<=W:=by
   subst w s
   exact LJt F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have AUr (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases Ya i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=K2 r;rw[hr,hk] at this;contradiction
   have h:=AsU r
   rw[hr,hk] at h
   contradiction
  have Adi:=p.Adi s d d1 W AB3 G fp mv z zS onF AGy m b agree Bri AUr div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF Adi
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (FFA x AZg depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB Polynomial ubi ubw ucq ufW
open ul7 uf8 ug8
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4650
local notation (priority := high) "X" => Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem O5I {w W WF s q T H J d d1 e β:ℕ} {AB3:K->ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (ex:E->I)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i) \/(∃ j:E,ex j=i/\depth=b i))
  (K2:∀j:E,k (ex j)=2)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (LJh:AAE w F<=WF) (MC4:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w (W+9300*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀j:E,(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:AEG K)^3*L j)
  (CWg:∀j:E,BW5 (localized (x (ex j)) (y (ex j)) fc)
    ((X:AEG K)^3) (L j) depth (A4t (x (ex j)) (y (ex j)) u))
  (U:Finset I) (S:Finset K) (lN:K->K[X]) (t:K[X])
  (p:Bcg F x y k U S lN t H)
  (ww:w=1048575) (ss:s=1860) (r:A8R F S (WF-(w-1)) e β)
  (ZI:(∀i,Asn (resultant F (source q T u) 1 s) (x i) (y i) (ALw (m i) (k i) s)) ->
    EGd F (source q T u) x y k U S lN t s d d1/\EZK x S lN t AB3 F (source q T u)/\
    Vi (F.resultant (source q T u) 1 s) w<=W+s*(WF-(w-1))):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.AQS F (x i) (y i) 1≠0)->AAO (k i) (m i) s d d1 (i∈U)<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,z∈S ->∀ (AGy:Finset I),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈AGy↔(lN z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈AGy->(uht.AQS F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈AGy then 2*A6W (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q' z (lN z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 obtain ⟨fp,mv,wc⟩:=ZI BSt
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using BSt (reg r)
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 have CWo (r:R):A3P (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.Uu F (x (reg r))):=by
  have h:=ord (reg r)
  rw[AsU r] at h
  simpa only [und.top F _ _ Uu.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv Uu.le
 obtain ⟨AkO,count,safe⟩:=u1O.AkO F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.GBb F _ _ (AsA r) (CWo r))
 have BCL (j a:ℕ):((Q.coeff j).coeff a).natDegree<=T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have XC:AkO.card<=Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=CRK x AZg depth Q proper loc
 have ln:=Dn2 x AZg depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at AjB
  rw[eq,natDegree_mul ln qn] at AjB
  omega
 have weight:Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1)):=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,FW5,add_comm] at h
  exact h
 refine ⟨Q',AkO,qn,qp,XC,u8K Q _ Q' proper eq _ BCL,weight,?_,?_⟩
 .intro i fhn
  have hr:=GBe x AZg depth i (y i) Q Q' qn eq
  have ho:AAO (k i) (m i) s d d1 (i∈U)<=YJ Q (x i) (y i):=by
   apply (CRI proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (BSt i)
  omega
 .intro z hz zS AGy pd onF agree Bri load
  let P:=lN z
  let n (i:I):=if i∈AGy then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣ABm (ZG G z) P:=by
   by_cases h:i∈AGy
   .rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.A6W (x i) (y i) z P fc (decode (width q T) u)
     (Ayv (decode (A4u q (T-H)) (v i))) (m i) (ABd i) (heq ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   .simp[b0]
   have hh:¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   rcases Ya i b0 with ⟨r,hr,dR⟩|⟨j,he,dE⟩
   case inr=>
    have dep:depth=b (ex j):=dE.trans (congrArg b he).symm
    rw[<-he,<-dep]
    exact u9N.GBT (x (ex j)) (y (ex j)) z P fc (decode (width q T) u)
     3 depth (L j) (BTn j) (CWg j) (heq ▸ onF) (he.symm ▸ hh)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.GBd F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (CWo r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(ABm (ZG G z) P).natDegree<=W:=by
   subst w s
   exact OdW F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have AUr (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   rcases Ya i hb with ⟨r,hr,_⟩|⟨r,hr,_⟩
   case inr=>have:=K2 r;rw[hr,hk] at this;contradiction
   have h:=AsU r
   rw[hr,hk] at h
   contradiction
  have Adi:=p.Adi s d d1 W AB3 G fp mv z zS onF AGy m b agree Bri AUr div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF Adi
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (FFA x AZg depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB ukL ueF
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem Rkw
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {AB3:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (K2:∀j:E',k (ex j)=2)
  (marks:∀ i,b i≠0 ->(∃ r,reg r=i/\br r=b i) \/(∃ j,ex j=i/\extra=b i))
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E'->AEG K')
  (BTn:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:AEG K')^3*L j)
  (A6n:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (lY:∀j:E',yN (F.coeff 1) (x (ex j))=0)
  (Kw:(W+11000*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (lN:K'->K'[X]) (t:K'[X])
  (p:Bcg F x y k U S lN t H)
  (vK:T+s*H+H<Fintype.card K') (tr:t.natDegree<Fintype.card K')
  (size:T+s*H+(J+4*s)*H<S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=ALw (m i) (k i) s)
  (YU:Brk A F x y R S lN t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h AB3)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:A8R F S (WF-(w-1)) e β)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ud2 E' s JB T H (fun _=>extra))+
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1)+
    Fintype.card (AMF w (W+11000*e-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w (W+11000*e) s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.AQS F (x i) (y i) 1≠0)->AAO (k i) (m i) s d d1 (i∈U)<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,z∈S ->∀ (Az:Finset I'),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈Az↔(lN z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈Az->(uht.AQS F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*A6W (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q z (lN z)=0:=by
 obtain ⟨e,ZI⟩:=p.M59 w W WF s q T J d d1 e β AB3 h R YU hw slope.le inv A5d hwf hy height
  vK tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.MpP hw hs hH Kw x y hy k m reg
  ex br (fun _=>extra) fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  (fun _=>(X:AEG K')^3) L (fun _=>2) (fun _=>bj) A6n
  (fun _=>IBf 3 (by decide)) hL lY e AN3
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 refine RWG (W:=W) hw hs x y reg AIv extra k m b br cover ex marks K2
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re L BTn er U S lN t p ww ss r ?_
 intro ord
 exact ZI u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open u3ZH
open ulB (A8R)
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem Rky
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R' E':Type} [Fintype E'] [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J JB d d1 h e β:ℕ} {AB3:K'->ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy:∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (AIv:Finset I') (extra:ℕ)
  (cover:∀ i∈AIv,∃ r,reg r=i/\br r=extra)
  (ex:E'->I') (K2:∀j:E',k (ex j)=2)
  (marks:∀ i,b i≠0 ->(∃ r,reg r=i/\br r=b i) \/(∃ j,ex j=i/\extra=b i))
  (fc:UK w WF 1->K'[X]) (F:Wa (Polynomial K'))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Ai0:Irreducible (AZy F)) (total:totalDegree F=5)
  (Uu:(F.coeff 1).natDegree=4) (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (AsU:∀ r,k (reg r)=2) (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E'->AEG K')
  (BTn:∀j:E',(localized (x (ex j)) (y (ex j)) fc).coeff 0=(X:AEG K')^3*L j)
  (A6n:∀j:E',L j≠0) (hL:∀j:E',ueF.Bounds (L j) 0 2 H)
  (lY:∀j:E',yN (F.coeff 1) (x (ex j))=0)
  (Kw:(W+9300*e)/(w-1)<=JB) (bj:2<=JB)
  (U:Finset I') (S:Finset K') (lN:K'->K'[X]) (t:K'[X])
  (p:Bcg F x y k U S lN t H)
  (vK:T+s*H+H<Fintype.card K') (tr:t.natDegree<Fintype.card K')
  (size:T+s*H+(J+4*s)*H<S.card) (qh:q<=H) (sj:s<=J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<=ALw (m i) (k i) s)
  (YU:Brk A F x y R S lN t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h AB3)
  (ww:w=1048575) (ss:s=1860) (jj:J=12149)
  (lo:w*(J+4*s)<=W+s*(WF-(w-1))) (r:A8R F S (WF-(w-1)) e β)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ud2 E' s JB T H (fun _=>extra))+
    Fintype.card (Rows e (β*1860) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1)+
    Fintype.card (AMF w (W+9300*e-AAE w F) (s-1) q (T-UT q F) (J-5))<
   Fintype.card (AMF w (W+9300*e) s q T J)+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E' s JB T H (fun _=>extra) (fun _=>2))):
  ∃ (Q:Nd (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q w+2*extra*AIv.card<=W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.AQS F (x i) (y i) 1≠0)->AAO (k i) (m i) s d d1 (i∈U)<=YJ Q (x i) (y i)+(if i∈AIv then 2*extra else 0))/\
   ∀ z ∉ E,z∈S ->∀ (Az:Finset I'),(lN z).natDegree<=w->ABm (ZG F z) (lN z)=0 ->
    (∀ i,i∈Az↔(lN z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈Az->(uht.AQS F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*A6W (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+AB3 z ->
    BCHKSSubstitutionVanish.triEval Q z (lN z)=0:=by
 obtain ⟨e,ZI⟩:=p.PfD w W WF s q T J d d1 e β AB3 h R YU hw slope.le inv A5d hwf hy height
  vK tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,er,ez⟩:=udj.MpP hw hs hH Kw x y hy k m reg
  ex br (fun _=>extra) fc F heq height ADE slope inv Ai0 total AY6 ord ATb
  (fun _=>(X:AEG K')^3) L (fun _=>2) (fun _=>bj) A6n
  (fun _=>IBf 3 (by decide)) hL lY e AN3
 have deg:=udj.uq4 F (source q T u) s J (AY6 0) Uu.le td
 refine O5I (W:=W) hw hs x y reg AIv extra k m b br cover ex marks K2
  fc F heq height ADE slope inv A5d hwf Uu ord AsU AsA
  u v n deg pr re L BTn er U S lN t p ww ss r ?_
 intro ord
 exact ZI u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end ProofsExcCapture73
