import ProximityPrize.SubmissionBinaryLower.AbOctPencil81
set_option Elab.async false
set_option linter.all false
section UnitAbRel60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
namespace hD3
theorem out(a u e n c:ℤ)(au:4*u<=a+e)(cn:a<=c+1)(ev:c%2=0)(a0:0<=a)
 (nn:0<=n)(ne:e<=2*n)(e0:0<=e)(cu:0<=u)(lo:a+n<=e+1):32*(2*u-n)<=16*u+8*c:=by
 by_cases t:4<=n
 ·by_cases g:4<=a<;>omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins(a b l y u e d r h:ℤ)(an:0<=a)(bn:0<=b)(ln:0<=l)(nn:0<=u)
 (hi:2*y+b+l<=a)(ee:(b+l+e)%2=0)(ue:4*u<=a+e)(de:d<=e)(dn:0<=d)
 (de0:(b+l+d)%2=0)(hn:0<=h)(hu:h<=1)(lh:l<=h)(rh:r<=h)(lr:0<r->l=0)
 (ter:r=0\/(r=1/\2<=b/\3<=d/\(d=3->3<=b))):
  16*y+16*(2*u-(e+h)/2)+48*r+8*l<=8*b+16*u+24*(2*(a/2)):=by
 rcases ter with s|⟨_,_,_,z⟩
 ·by_cases k:4<=a
  ·lia
  have ha:a=0\/a=1\/a=2\/a=3:=by lia
  rcases ha with rfl|rfl|rfl|rfl<;>by_cases m:b+l=0<;>by_cases p:l=0<;>lia
 have le:=lr (by omega)
 by_cases k:d=3
 ·have:=z k;lia
 by_cases p:b=2<;>lia
end hD3
section
open uzy
namespace Batch
variable (b:Batch g p i)
theorem liG(hq:q=1\/q=2)(w:Fin 4->K)(hw:∀j,w j∈b.W)(nw:(b.mat w b.u).det≠0):
 ∃R:Six,b.bM9 R true/\∃v:Col,(R.updateRow 5 v).det≠0:=by
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d:(Finset.univ.image w).card<=4:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 6->K:=![w 0,w 1,w 2,w 3,z,z]
 have h4 (j:Fin 4):a (j4 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 6):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Six:=Matrix.of fun j=>if j=5 then Pi.single 5 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 6)(n:j≠5):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=5 then _ else _)=_
  rw[if_neg n]
 refine⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply uzy.rank R (by rfl) _ (fun j=>C ((a j)^q))
 ·intro j
  rw[h4]
  exact(aU7.bmr hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 ·intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k4,pt,-map_pow]<;>ring
 ·rw[row 4 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j4 k4=b.mat w b.u by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h4]
  fin_cases k<;>rfl]
 exact nw
theorem fjl(R:Six)(good:b.bM9 R true)(v:Col):b.bM9 (R.updateRow 5 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem f9r(zero:∀w:Fin 6->K,(∀j,w j∈b.W)->(b.octMat81 w).det=0)(R:Six)(good:b.bM9 R true)(z:K)(hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 suffices h:∀j,∃w∈b.W,(R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))) j=pt (b.u w) (b.β w) (C (w^q)) by
  choose w hw he using h
  have r:R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))=b.octMat81 w:=by ext j k:1;exact congrFun (he j) k
  rw[r];exact zero w hw
 intro j
 by_cases n:j=5
 ·subst j;exact⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace uzy
def P(L:Col)(a b:K[X]):K[X]:=b^2*L 0+a*b*L 1+a^2*L 2
def Q(L:Col)(a b:K[X]):K[X]:=b^2*L 3+a*b*L 4+a^2*L 5
def pv(a b:K[X]):Col:=![b^2,a*b,a^2,0,0,0]
def qv(a b:K[X]):Col:=![0,0,0,b^2,a*b,a^2]
def cof(R:Six):Col:=R.transpose.adjugate 5
theorem update(R:Six)(v:Col):(R.updateRow 5 v).det=cof R ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem peq(R:Six)(a b:K[X]):(R.updateRow 5 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq(R:Six)(a b:K[X]):(R.updateRow 5 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem glE(L:Col)(u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def cEC(L:Col)(a b:K[X]):Fin 4->K[X]:=
 ![b*L 1+a*L 2,b*L 2,b*L 4+a*L 5,b*L 5]
theorem i6m(L:Col)(a b u β t:K[X])
 (n:a+t*b≠0)(e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0)(q:Q L a b=0):
 (![u,t*u,β,t*β]:Fin 4->K[X]) ⬝ᵥ cEC L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[cEC,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at *
 linear_combination b^2*e-u*p+β*q+
  (u*(a*b*L 1+a^2*L 2+t*a*b*L 2)+β*(b^2*t*L 4+b^2*t^2*L 5+a*b*t*L 5))*CharTwo.two_eq_zero (R:=K[X])
theorem div_zero(L:Col)(a b:K[X])(n:b≠0)(p:P L a b=0)(q:Q L a b=0)
 (e:cEC L a b=0):L=0:=by
 have d2:L 2=0:=(mul_eq_zero.mp (congrFun e 1:b*L 2=0)).resolve_left n
 have d5:L 5=0:=(mul_eq_zero.mp (congrFun e 3:b*L 5=0)).resolve_left n
 have d1:L 1=0:=(mul_eq_zero.mp (show b*L 1=0 by simpa [cEC,d2] using congrFun e 0)).resolve_left n
 have d4:L 4=0:=(mul_eq_zero.mp (show b*L 4=0 by simpa [cEC,d5] using congrFun e 2)).resolve_left n
 simp[P,Q,d1,d2,d4,d5,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d4,d5,p,q]
end uzy
end adR
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbRel60
section UnitAbPencil60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 585000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
theorem hRI(a d:K[X])(j:Fin 6):
 (pv a d j).natDegree<=2*max a.natDegree d.natDegree/\
 (qv a d j).natDegree<=2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree<=a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem hST(R:Six)(good:b.bM9 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree<=5000000/\(H=0->P0=0/\Q0=0):=by
 intro L P0 Q0 H
 classical
 let T:=b.W.filter fun z=>∃j:Fin 6,j≠5/\R j=pt (b.u z) (b.β z) (C (z^q))
 have tn:T.Nonempty:=by
  obtain⟨w,hw,ew⟩:=good 0 (.inl (by decide))
  exact⟨w,Finset.mem_filter.mpr ⟨hw,0,by decide,ew⟩⟩
 obtain⟨z,hzT,β⟩:=Finset.exists_max_image T (fun z=>(b.β z).natDegree) tn
 obtain⟨hz,idx,hi,hr⟩:=Finset.mem_filter.mp hzT
 have mx (v:Col)(w:K)(hw:w∈b.W)
   (e:∃j:Fin 6,j≠5/\(R.updateRow 5 v) j=pt (b.u w) (b.β w) (C (w^q))):
   (b.β w).natDegree<=(b.β z).natDegree:=by
  obtain⟨j,hj,ej⟩:=e
  rw[Matrix.updateRow_ne hj] at ej
  exact β w (Finset.mem_filter.mpr ⟨hw,j,hj,ej⟩)
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain⟨wd,wu⟩:=b.W60 hz
 have da:=b.f8y _ (b.fjl R good (pv (p.B 0) (p.B 1))) hz (mx _) W
   (fun k=>by rw[Matrix.updateRow_self];exact(hRI (p.B 0) (p.B 1) k).1)
 have db:=b.f8y _ (b.fjl R good (qv (p.B 0) (p.B 1))) hz (mx _) W
   (fun k=>by rw[Matrix.updateRow_self];exact(hRI (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree<=_ at da
 change Q0.natDegree<=_ at db
 change W<=_ at wd
 have kd:=i9O b.k
 constructor
 ·have βd:=b.βdg hz
  have ud:b.bAQ hz<=135264:=min_le_left _ _
  apply(natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree<=b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.iMP _ (b.fjl R good (pv (p.B 0) (p.B 1))) nz hz idx (by rw[Matrix.updateRow_ne hi];exact hr) (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem jjs(zero:∀w:Fin 6->K,(∀j,w j∈b.W)->(b.octMat81 w).det=0)(R:Six)(good:b.bM9 R true)(w:Fin 4->K)(hw:∀j,w j∈b.W)(nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0){v:Col}(nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*uzy.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain⟨a,c⟩:=(b.hST R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (gOs (b.mat w b.u) nw (cEC (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.f9r zero R good (w j) (hw j)
  rw[update,glE] at h
  exact i6m (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end adR
end TD
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
section
theorem gbf{z:K}(hz:z∈b.W)(x:F)(ht:v4 i x b.T=0)(ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(aol i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.u7I hz x ht).2.2.2)
theorem jec{z:K}(hz:z∈b.W)(L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.edh z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.gbf hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,uzy.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=bJW i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=agM i x (mul_ne_zero (b.βn hz) dn) dv
 rw[Kh i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem lpF(nf:¬(f.restrict b.sub).aAR)(hq:q=1\/q=2):
 ∃U⊆b.W,2600000000<=U.card/\∀w:Fin 4->K,(∀j,w j∈U)->(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4->K,(∀j,w j∈b.W)->(b.mat w b.u).det=0
 ·exact⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2600000000<=U.card/\∀z∈U,b.edh z by
  obtain⟨U,sub,card,red⟩:=this
  exact⟨U,sub,card,b.eqF sub red⟩
 by_cases n:p.B 1=0
 ·have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[age.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain⟨U,sub,sz,a⟩:=b.gaH hq _ hn (by omega)
  refine⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.gbf (sub hz) x ht ff
  rw[e] at h;exact(a z hz x ht ff h).elim
 by_cases zero:∀w:Fin 6->K,(∀j,w j∈b.W)->(b.octMat81 w).det=0
 case neg=>
  push Not at zero
  obtain⟨a,ha,na⟩:=zero
  exact b.octMany81 nf hq n a ha na
 obtain⟨R,su,v,dv⟩:=b.liG hq w hw nw
 have hn:=b.jjs zero R su w hw nw n dv
 obtain⟨U,sub,sz,a⟩:=b.gaH hq _ hn (b.hST R su).1
 refine⟨U,sub,sz,fun z hz=>b.jec (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.f9r zero R su z (sub hz)
 rw[update,glE] at t
 exact t
theorem aJ1(nf:¬(f.restrict b.sub).aAR)(hq:q=1\/q=2):Nonempty (Pen b):=by
 have gd (z:K)(hz:z∈b.W)(e:K[X])(da:e∣b.u z)(db:e∣b.β z):e.natDegree<=64105:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact((b.row z hz).k2m _ _ da db).1
 obtain⟨U,su,card,d0⟩:=b.lpF nf hq
 obtain⟨V,sub,sz,a,d,c,e,L,eq,k,md⟩:=l3i hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.βdg (su h)) (fun z h=>gd z (su h)) d0
 let R:K->K[X]:=fun z=>(a+b.k.m*c)+C (z^q)*(d+b.k.m*e)
 have pr:ueG V (max 0 (q+0)) R:=
   (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 have fact (z:K)(hz:z∈V):b.A z=L z*R z:=by
  rw[b.au (su (sub hz)),(eq z hz).2.1,(eq z hz).2.2]
  unfold R;ring
 have rn (z:K)(hz:z∈V):R z≠0:=by
  intro n
  have h:=fact z hz
  rw[n,mul_zero,b.ae (su (sub hz))] at h
  exact(b.row z (su (sub hz))).an h
 obtain⟨P,ps,pc,pe⟩:=pr.cMb i (Finset.Subset.refl V)
   (Finset.card_pos.mp (by omega)) rn jF
 rw[UZ] at pc
 have bigP:2585000000<=P.card:=by rcases hq with h|h<;>rw[h] at pc<;>norm_num at pc<;>omega
 let M:=fun j=>(L j).natDegree
 obtain⟨t,_,EV⟩:∃t∈Finset.range 64106,40099<(P.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[<-Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.range 64106) (f:=M)
    (fun{j} hj=>Finset.mem_range.mpr (by have:=(eq j (ps hj)).1;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=P.filter fun j=>M j=t
 have hp:H⊆P:=Finset.filter_subset ..
 have hs:=hp.trans ps
 refine⟨⟨H,hs.trans (sub.trans su),EV,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz=>md z (hs hz),
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_,?_⟩⟩
 ·exact fun z hz=>fact z (hs hz)
 ·rcases k with ⟨kd,ke⟩|ne
  ·left;simp[kd,ke]
  ·right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
 ·intro z hz w hw x pos
  have xm:x∈(jF.map i).roots.toFinset:=Multiset.mem_toFinset.mpr
    ((mem_roots (aMI i aat)).mpr ((aol i x aat).mp pos))
  exact congrArg (fun n:ℕ=>(n:ℤ)) (pe z (hp hz) w (hp hw) x xm)
end
end Batch
end adR
end TD
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbPencil60
