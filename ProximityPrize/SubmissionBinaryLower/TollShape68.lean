import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace ufN
section
def height(d k:ℕ):ℕ:=
 if k<2400 then
  (21666740000+460114800*d-1048575*k-2065700*(13028-k))/2+1
 else if k<9028 then
  (21641740000+460114800*d-1048575*k-2065700*(13028-k))/2+1
 else
  (21740000000+460114800*d-1048575*k-2094152*(13028-k))/2+1
def charge(d k:ℕ):ℤ:=(5900-free 2200 1180 k:ℕ)*(height d k:ℤ)
def ant(a b c e:ℤ)(k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
lemma delta(a b c e:ℤ)(k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5900-free 2200 1180 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(m:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=177489989517311425+17848324709670000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4080,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:5900-free 2200 1180 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let l:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have b:=chunk d 4080 8800 5 (-20400) 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 9028 0 23600 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 9028 13028 0 23600 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 13028 19590 0 23600 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4080<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1180 19589 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(354979979034622850+35696649419340000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5900-free 2200 1180 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji(d k:ℕ):ℤ:=(8210-free 2200 1642 k:ℕ)*(height d k:ℤ)
lemma uoq(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 2200 1642 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold uji
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma u88(d:ℕ)(n:36<=d):
  ∑ k∈Finset.range 19590,uji d k<=246425988000613504+26581622243169000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2232,uji d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:8210-free 2200 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let b:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have c:=uoq d 2232 2400 5 (-11160) 1017125 b (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,b];split_ifs<;>omega)
 have h:=uoq d 2400 8800 5 (-11160) 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=uoq d 8800 9028 0 32840 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have m:=uoq d 9028 13028 0 32840 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have l:=uoq d 13028 19590 0 32840 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2400<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2232<=2400 by decide),z]
 unfold ant at c h j l m
 dsimp[e,f,g,b] at c h j l m
 linarith only[c,h,j,l,m]
end
section
abbrev utV(q d:ℕ):=rows 2200 1642 19589 q (height d)
lemma u8F(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (utV q d)<=q*(492851976001227008+53163244486338000*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 2200 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2(a:Bool)(d:ℕ):ℕ:=
 if a then d else if d=0 then 0 else d
def ufI(a:Bool):ℕ:=if a then 1180 else 1642
end
section
lemma u1q(a:Bool)(q d:ℕ)(b:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI a) 19589 q (height (d+1)))<=
   q*(546015220487565008+53163244486338000*(ue2 a d:ℤ)):=by
 cases a
 ·apply(u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply(MS q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
def ej9(b a:Bool)(d:ℕ):ℕ:=
 if a then (d*672-1921)/1000 else ue2 b d
lemma nXy(b a:Bool)(q d:ℕ)(c:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI (b||a)) 19589 q (height (d+1)))<=
   q*(546015220487565008+53163244486338000*(ej9 b a d:ℤ)):=by
 cases a
 ·cases b
  ·exact u1q false q d c
  exact u1q true q d c
 simp only[Bool.or_true,ej9,if_true,ufI]
 apply(MS q (d+1) (by omega)).trans
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
 omega
private lemma ups(x a b u m W C:ℕ)(d:a<=x)(e:x<=b)
  (j:a*m+W<=C+a*u)(k:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 ·have c:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m d
  have g:=Nat.mul_le_mul_right u d
  omega
 ·have c:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at c
  have f:=Nat.mul_le_mul_right m e
  have g:=Nat.mul_le_mul_right u e
  omega
lemma u7L(a:ℕ)(E:a<=1642) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (N:36<=d)(J:d<=11650)(u:A≠0)(D:A.natDegree<=382597)
  (z:100000000000<=g.S.card)(o:1000000000000000<=Fintype.card K)
  (l:W+13028*2097152<=21840000000+441000000+13028*13000+13028*U.card)
  (b:W+4000*2097152<=21600000000+200000000+4000*13000+4000*U.card)
  (f:1940000<=U.card)(c:U.card<=2097152)(C:W<=21740000000+75000000)
  (L:w=1048575)(M:j=19589)(H:h=12990)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (r:F.natDegree<=1)(p:contactDeriv F=0)
  (v:g.aZz A F x P t a B)
  (top:ℕ)(O:top<=460092400*q):
  azj (rows 2200 a 19589 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.bH2 460114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ u ?_ ?_ (by omega) ?_ F P t r p (by decide) (by omega) v
 ·omega
 ·intro k s
  have G:=Nat.mul_le_mul (show 12990-k<=13028 by omega) c
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d z
  omega
 intro k s
 have n:=Nat.mul_le_mul_left (13028-k) f
 have m:(13028-k)*U.card<=(12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw[Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21641740000+400000000)
   (by omega) (by omega) (by linarith only[b]) (by linarith only[l])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21641740000+380000000)
   (by omega) (by omega) (by linarith only[b]) (by linarith only[b,l])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21740000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-C;omega) (by linarith only[b])
  rw[mul_comm _ 2094152] at e
  omega
lemma frp(b:ℕ)(a:ℕ)(H:a<=1642) [Fintype K]{ι:Type}{q d:ℕ}(g:Graph K q d)
  (w W j h:ℕ)(B:K->ℕ)(A:K[X])(x:ι↪K)(y:ι->K[X])(U:Finset ι)(yd:∀i,(y i).natDegree<=q)
  (z:36<=d)(M:d<=11650)(C:A≠0)(G:A.natDegree<=382597)
  (r:7000000000<=g.S.card)(p:1000000000000000<=Fintype.card K)
  (m:W+13028*2097152<=21840000000+441000000+13028*13000+13028*U.card)
  (c:W+4000*2097152<=21600000000+200000000+4000*13000+4000*U.card)
  (l:1940000<=U.card)(f:U.card<=2097152)(E:W<=21740000000+75000000)
  (N:w=1048575)(O:j=19589)(L:h=12990)
  (F:ContactPoly (Polynomial K))(P:K->K[X])(t:K[X])
  (u:F.natDegree<=1)(s:contactDeriv F=0)
  (D:g.ech b A F x P t a B)
  (top:ℕ)(Q:top<=460092400*q):
  azj (rows 2200 a 19589 q (height (d+1)) ⊕ Graph.dFC q d b) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.mMB b 460114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ C ?_ ?_ (by have:=Graph.i9m b;omega) ?_ F P t u s (by decide) (by omega) D rfl rfl (by omega) (by decide) z r
 ·omega
 ·intro k v
  have J:=Nat.mul_le_mul (show 12990-k<=13028 by omega) f
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d r
  omega
 intro k v
 have n:=Nat.mul_le_mul_left (13028-k) l
 have o:(13028-k)*U.card<=(12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw[Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21641740000+400000000)
   (by omega) (by omega) (by linarith only[c]) (by linarith only[m])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21641740000+380000000)
   (by omega) (by omega) (by linarith only[c]) (by linarith only[c,m])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21740000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-E;omega) (by linarith only[c])
  rw[mul_comm _ 2094152] at e
  omega
end
end ufN
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitRowShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
lemma hFm(f:ℕ->ℕ)(n k r a:ℕ)(e:8*n+k=8785)(bound:∀j∈Finset.range 19590,f j<=4400)
  (b:∀i<10805,f i=0)
  (d:∀i<8*n,f (10805+i)=r*(i/8+1))
  (last:∀i< k,f (10805+(8*n+i))=a):
  (∑i∈Finset.range 19590,(4400-f i))+r*(4*n*(n+1))+k*a=19590*4400:=by
 have g:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=10805+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10805) (fun i c=>b i (Finset.mem_range.mp c)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-ei8,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i c=>d i (Finset.mem_range.mp c))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i c=>last i (Finset.mem_range.mp c))
   _=_:=by simp
 rw[add_assoc,<-g,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(4400:ℕ):=Finset.sum_congr rfl (fun j h=>Nat.sub_add_cancel (bound j h))
  _=_:=by simp
lemma hCH(d l:ℕ)(b:l<=d):
  Fintype.card (uru 2200 10789 d l)=63012400*(d-l)+58587264*l:=by
 have c:(∑i∈Finset.range 19590,(4400-lo50 2200 10789 i))=63012400:=by
  have:=hFm (lo50 2200 10789) 879 1753 5 4400 (by decide)
   (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega) (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega)
  exact(show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=19590*4400->u=63012400 by intro u;omega) _ this
 have a:(∑i∈Finset.range 19590,(4400-av9 2200 10789 i))=58587264:=by
  have:=hFm (av9 2200 10789) 628 3761 7 4400 (by decide)
   (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega) (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega)
  exact(show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=19590*4400->u=58587264 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-u6i 2200 10789 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-c,<-a,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i a
 unfold f u6i
 have E:lo50 2200 10789 i<=av9 2200 10789 i/\av9 2200 10789 i<=4400:=by
  unfold lo50 av9 avl;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [b,E.1,E.2,E.1.trans E.2]
 ring
lemma k4d(d:ℕ):Fintype.card (a5W 2200 10789 d)=64670522*d:=by
 unfold a5W
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-urf 2200 10789 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (10790+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 10790,f k)=10790*4400:=by
  calc
   _ = ∑_∈Finset.range 10790,4400:=Finset.sum_congr rfl fun k a=>by
    replace a:=Finset.mem_range.mp a
    unfold f urf uwe;omega
   _=_:=by simp
 have c:(∑k∈Finset.range 3,f (10790+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1317,f (10790+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k a
  unfold f urf uwe;omega
 have b:(∑k∈Finset.range 7480,(f (10790+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k a=>by
    replace a:=Finset.mem_range.mp a
    unfold f urf uwe;omega
   _=_:=by simp
 have e:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k a;replace a:=Finset.mem_range.mp a;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact fxb 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at b
 have g:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=eDl 3740
 omega
end akH
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitCountShape68
section UnitTollShape68
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace uiv
section
def A48:ℕ:=1476421
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(L:ℕ):ℕ:=
 7200*A48+382*(regular f).card+5580*L+1400*(three f).card+10200*(U).card-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 3600)
 else if f.k i=2 then (if i∈regular f then 3791 else 3600)
 else 4300
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 191 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*tH m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2199)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b M:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 0 0 +
 (n₁:ℤ)*Ka q T H 3600 1 +
 (b:ℤ)*Ka q T H 3600 2 +
 (a:ℤ)*Ka q T H 3791 2 +
 (n₃:ℤ)*Ka q T H 4300 3 +
 (M:ℤ)*(Ka q T H 0 1-Ka q T H 3600 1)
lemma un7{r s:I->K}{q:ℕ}
  (f:Model r s q)(U:Finset I)(t:∀i∈U,f.k i=1)(T H:ℕ)(p: ∀ i,f.k i<=3):
  let o:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card o.card (U).card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let d:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have e: ∀ i:I,
   Ka q T H (tY f U i) (f.k i) =
   (if i∈l then Ka q T H 0 0 else 0) +
   (if i∈m then Ka q T H 3600 1 else 0) +
   (if i∈c then Ka q T H 3600 2 else 0) +
   (if i∈d then Ka q T H 3791 2 else 0) +
   (if i∈n then Ka q T H 4300 3 else 0) +
   (if i∈U then Ka q T H 0 1-Ka q T H 3600 1 else 0):=by
  intro i
  have u:=p i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases j:i∈U
  ·have b:=t i j
   have g:=a (by omega)
   simp[l,m,c,d,n,b,g,tY,j]
  interval_cases b:f.k i
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·by_cases hr:i∈regular f<;>simp[l,m,c,d,n,b,hr,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
 simp only[e,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
lemma un6{o p:I->K}{q:ℕ}(f:Model o p q)
  (U:Finset I)(x:∀i∈U,f.k i=1)(n: ∀ i,f.k i<=3)(t:5242874<=f.WF)(s:f.WF<=5625471)
  (L:ℕ)(Az:Finset I)(v:L<=(Az.filter fun i=>f.k i=0).card)(r:A48<=Az.card)(c:three f⊆Az)(j:U⊆Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (8700) (i∈U) else 2*ufg f i:=by
 have d (i:I):
   ((if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (8700) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (382:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (7200:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (10200:ℤ) else 0):=by
  have y:=n i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases g:i∈U
  ·have b:=x i g
   have l:=a (by omega)
   have e:=j g
   simp[e,l,three,b,tY,DC.al6,g]
  by_cases e:i∈Az
  ·interval_cases b:f.k i
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·by_cases hr:i∈regular f<;>simp[e,hr,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
  ·have w:i ∉ three f:=fun u=>e (c u)
   by_cases hr:i∈regular f<;>simp[e,hr,w,ufg,g]
 have m:((∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (8700) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   382*((regular f).card:ℤ)+1400*((three f).card:ℤ)+7200*(Az.card:ℤ) +
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+10200*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[m]
 unfold ufJ A48 at *
 omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=19589 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=460092400*q) /\
  tG Q wY<=24100000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=261300000)
def bOk(q:ℕ):aax:=
 ⟨true,812,10015562181,154,154,427692,8347773462,(if q=1 then 18361238491 else 32549684793),0,0⟩
open ucb
lemma bBT{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (4579999999900000000*q):=
  adN.lineOrder Q 3600 19589 (460092400*q) 24100000000 261300000
   (bOk q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>by
    have h:=arE z (Finset.mem_sdiff.mp d).1
    have g:A48<=ubx.A:=by decide
    omega)
 refine⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private lemma uow:
  oN 1048575 2200 10790 2201 =
   ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqP:
  oN 1048575 2200 10790 10789 =
   ![21321195,126286549530,0,132420896113372350,963745039771077940750,0,0,0]:=by
 apply Iq 1048575 2200 10790 2201 4294 0 2200 0 2201 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 2200 10790 10790 =
   ![21323395,126310285330,0,132445784877438450,964013564646587093650,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,Xp,fqP]
 decide+kernel
private lemma uoy:
  ae3 1048575 2200 10790 =
   (21323395,126310285330,132445784877438450,964013564646587093650):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 2199 10785 2200 =
   ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqO:
  oN 1048575 2199 10785 10784 =
   ![21301608,126112152428,0,132238027703124308,961968287848420486478,0,0,0]:=by
 apply Iq 1048575 2199 10785 2200 4292 0 2199 0 2200 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 2199 10785 10785 =
   ![21303807,126135866444,0,132262893625034807,962236441950303307694,0,0,0]:=by
 rw[show (10785:ℕ)=10784+1 by decide,Xp,fqO]
 decide+kernel
private lemma uov:
  ae3 1048575 2199 10785 =
   (21303807,126135866444,132262893625034807,962236441950303307694):=by
 rw[uj1,uou];rfl
lemma un8(W q T:ℕ)(h:1048575*10789<=W)(r:q*10789<=T+1):
  (aay 1048575 W 2200 q T 10789 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
    (((T:ℤ)+1)*132445784877438450-q*964013564646587093650):=by
 have a:=ulF 1048575 W 2200 q T 10789 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*10784<=W-WF)(r:q*10784<=T-H+1):
  (aay 1048575 (W-WF) 2199 q (T-H) 10784 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
    (((T:ℤ)-H+1)*132262893625034807-q*962236441950303307694):=by
 have a:=ulF 1048575 (W-WF) 2199 q (T-H) 10784 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
end
section
def agh(q H n₀ M dt:ℕ):ℤ:=
 let T:=460000000*q
 (n₀:ℤ)*20419245*((T:ℤ)+14980*H+1)+
 (dt:ℤ)*64670522*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(9800^2-1100^2))*((T:ℤ)+21789*H+1)
def amx(q o d a:ℕ):ℤ:=
 (q:ℤ)*(if 2<=o then (546015220487565008+53163244486338000*d+2*(DC.Graph.k76 o:ℤ)*(2*(DC.Graph.k76 o:ℤ)+1)*(38000000000+460114800*d)) else 546015220487565008*o+53163244486338000*d)
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d:ℕ):ℤ:=
 let T:=460000000*q
 ((W+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
  (((T:ℤ)+1)*132445784877438450-q*964013564646587093650)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
  (((T:ℤ)-H+1)*132262893625034807-q*962236441950303307694)) -
 2*(uhE q T H n₀ n₁ n₃ a b M +
  (a:ℤ)*(MY 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
  agh q H n₀ M dt)-amx q o d (2*n₀+dt)
end
section
lemma ulu:
  rankKerD 0 2200=0/\tH 0 2200=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ult:
  rankKerD 0 2199=0/\tH 0 2199=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulx:
  rankKerD 3600 2200=21585108100/\tH 3600 2200=69428241810650:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulw:
  rankKerD 3599 2199=21564228100/\tH 3599 2199=69338360023150:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulv:
  rankKerD 3598 2199=21550814999/\tH 3598 2199=69281394064652:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulz:
  rankKerD 3791 2200=24229502336/\tH 3791 2200=80910975558910:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uly:
  rankKerD 3789 2199=24192537145/\tH 3789 2199=80746492755790:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul1:
  rankKerD 4300 2200=32060643450/\tH 4300 2200=117622352553750:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul0:
  rankKerD 4297 2199=31999713047/\tH 4297 2199=117323716601958:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
abbrev Data(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X]):=
 DC.auN f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
lemma u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (b:p.E.natDegree=U.card)(e:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(g:β<=1)(tight:β=0->p.tight=true):
  (Fintype.card (p.aBU 2200 10789 (460000000*q+2200*mixed q f.F) 6390 8700):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(460000000*q+2200*mixed q f.F+1)
   <= agh q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=460000000*q
 have c:p.E.natDegree<=t.natDegree:=by omega
 have a:(Fintype.card (DC.akH.upc p.tight 2200 10789 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=64670522*t.natDegree:=by
  rcases(show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (DC.akH.upc true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 10789 t.natDegree p.E.natDegree) by rfl,
    DC.akH.hCH _ _ c]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (DC.akH.upc false 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.a5W 2200 10789 t.natDegree) by rfl,
    DC.akH.k4d]
   omega
  | true=>
   rw[show Fintype.card (DC.akH.upc true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 10789 t.natDegree p.E.natDegree) by rfl,
    DC.akH.hCH _ _ c]
   omega
 have d:=mul_le_mul_of_nonneg_right a
  (show (0:ℤ)<=460000000*q+2200*mixed q f.F+1 by positivity)
 unfold DC.auN.aBU
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,DC.aBP.count,
  Fintype.card_prod,DC.aBP.count,Fintype.card_prod,cRl,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold agh count
 rw[b] at e
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((460000000:ℤ)*q+21789*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6390*(6390+1)/2:ℕ)=20419245 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[b] at d ⊢
 linarith only[h,d]
end
section
noncomputable def amA (U:Finset I)(L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=amA f U L dt B+2200*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card
lemma part(e:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have j:(three f).card=count f.k 3:=rfl
 have b:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have l: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have m:=e i
   have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[a (by decide)]
   ·simp[a (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[a (by decide)]
  have g:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>l i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at g
  have d:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[d] at g
  exact g
 exact b
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
lemma floor(a:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine⟨?_,(Finset.card_le_univ _).trans ahk.ahW.le⟩
 have b (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=a i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>b i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
lemma cRK(U:Finset I)(i:I)(a:i∈high f):
  12990<=UL (tY f U i) (f.k i) 2200:=by
 have h:f.k i=2:=(Finset.mem_filter.mp a).2
 simp[tY,UL,h]
 split_ifs<;>decide
def bfh(dt B:ℕ):Prop:=
 2200*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8800*dt+B <=
  2200*(234963+2*count f.k 3)+261100000
lemma bbW(m:5242874<=f.WF)(c:∀i,f.k i<=3)(dt B:ℕ)(s:bfh f dt B)
  (Az:Finset I)(g:A48<=Az.card)(b:three f⊆Az):
  2200*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8800*dt+B<=261100000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have e (i:ℕ):a i<=count f.k i:=Finset.card_le_card fun j q=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp q).2⟩
 have n:count f.k 3<=a 3:=Finset.card_le_card fun i l=>
  Finset.mem_filter.mpr ⟨b l,(Finset.mem_filter.mp l).2⟩
 have t:(Az.filter fun j=>3<=f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (c j) h,fun h=>h.ge⟩
 have d:a 0+a 1+a 2+a 3=Az.card:=by
  have r (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=c i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>r i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[t]
 have o:=e 0
 have p:=e 1
 unfold bfh at s
 unfold A48 at g
 unfold a at o p n d ⊢
 rw[show wY-1=1048574 by decide]
 omega
