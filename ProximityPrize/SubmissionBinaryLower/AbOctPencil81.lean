import ProximityPrize.SubmissionBinaryLower.AbOctGlobal81
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
section
open oct81
namespace Batch
variable (b:Batch g p i)
def octMat81(w:Fin 6->K):uzy.Six:=Matrix.of fun j=>uzy.pt (b.u (w j)) (b.β (w j)) (C ((w j)^q))
theorem octExtend81(hq:q=1\/q=2)(w:Fin 6->K)(hw:∀j,w j∈b.W)(nw:(octMat81 b w).det≠0):
 ∃R:Eight,b.su81 R true/\∃v:Col,(R.updateRow 7 v).det≠0:=by
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d:(Finset.univ.image w).card<=6:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 8->K:=![w 0,w 1,w 2,w 3,w 4,w 5,z,z]
 have h6 (j:Fin 6):a (j6 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 8):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Eight:=Matrix.of fun j=>if j=7 then Pi.single 7 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 8)(n:j≠7):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=7 then _ else _)=_
  rw[if_neg n]
 refine⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply oct81.rank R (by rfl) _ (fun j=>C ((a j)^q))
 ·intro j
  rw[h6]
  exact(aU7.bmr hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 ·intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k6,pt,-map_pow]<;>ring
 ·rw[row 6 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j6 k6=octMat81 b w by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h6]
  fin_cases k<;>rfl]
 exact nw
theorem octJs81(R:Eight)(good:b.su81 R true)(v:Col):b.su81 (R.updateRow 7 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem octFill81(nf:¬(f.restrict b.sub).aAR)(R:Eight)(good:b.su81 R true)(z:K)(hz:z∈b.W):
 (R.updateRow 7 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.octDet8 nf
 intro j _
 by_cases n:j=7
 ·subst j;exact⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace oct81
def P(L:Col)(a b:K[X]):K[X]:=b^3*L 0+a*b^2*L 1+a^2*b*L 2+a^3*L 3
def Q(L:Col)(a b:K[X]):K[X]:=b^3*L 4+a*b^2*L 5+a^2*b*L 6+a^3*L 7
def pv(a b:K[X]):Col:=![b^3,a*b^2,a^2*b,a^3,0,0,0,0]
def qv(a b:K[X]):Col:=![0,0,0,0,b^3,a*b^2,a^2*b,a^3]
def cof(R:Eight):Col:=R.transpose.adjugate 7
theorem updateAux{n:ℕ}(R:Matrix (Fin n) (Fin n) K[X])(v:Fin n->K[X])(j:Fin n):
 (R.updateRow j v).det=R.transpose.adjugate j ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem update(R:Eight)(v:Col):(R.updateRow 7 v).det=cof R ⬝ᵥ v:=updateAux R v 7
theorem peq(R:Eight)(a b:K[X]):(R.updateRow 7 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq(R:Eight)(a b:K[X]):(R.updateRow 7 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem glE(L:Col)(u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def cEC(L:Col)(a b:K[X]):Fin 6->K[X]:=
 ![b^2*L 1+a*b*L 2+a^2*L 3,b^2*L 2+a*b*L 3,b^2*L 3,
   b^2*L 5+a*b*L 6+a^2*L 7,b^2*L 6+a*b*L 7,b^2*L 7]
theorem i6m(L:Col)(a b u β t:K[X])
 (n:a+t*b≠0)(e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0)(q:Q L a b=0):
 uzy.pt u β t ⬝ᵥ cEC L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[cEC,uzy.pt,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at *
 linear_combination b^3*e-u*p+β*q+
  (u*(a*b^2*L 1+a^2*b*L 2+a^3*L 3+t*a*b^2*L 2+t*a^2*b*L 3+t^2*a*b^2*L 3)+
  β*(b^3*t*L 5+b^3*t^2*L 6+b^3*t^3*L 7+t*a*b^2*L 6+t*a^2*b*L 7+t^2*a*b^2*L 7))*CharTwo.two_eq_zero (R:=K[X])
theorem div_zero(L:Col)(a b:K[X])(n:b≠0)(p:P L a b=0)(q:Q L a b=0)
 (e:cEC L a b=0):L=0:=by
 have m:=pow_ne_zero 2 n
 have d3:L 3=0:=(mul_eq_zero.mp (congrFun e 2:b^2*L 3=0)).resolve_left m
 have d7:L 7=0:=(mul_eq_zero.mp (congrFun e 5:b^2*L 7=0)).resolve_left m
 have d2:L 2=0:=(mul_eq_zero.mp (show b^2*L 2=0 by simpa [cEC,d3] using congrFun e 1)).resolve_left m
 have d6:L 6=0:=(mul_eq_zero.mp (show b^2*L 6=0 by simpa [cEC,d7] using congrFun e 4)).resolve_left m
 have d1:L 1=0:=(mul_eq_zero.mp (show b^2*L 1=0 by simpa [cEC,d3,d2] using congrFun e 0)).resolve_left m
 have d5:L 5=0:=(mul_eq_zero.mp (show b^2*L 5=0 by simpa [cEC,d7,d6] using congrFun e 3)).resolve_left m
 simp[P,Q,d1,d2,d3,d5,d6,d7,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d3,d5,d6,d7,p,q]
end oct81
open oct81
namespace Batch
variable (b:Batch g p i)
theorem octSize81(a d:K[X])(j:Fin 8):
 (pv a d j).natDegree<=3*max a.natDegree d.natDegree/\
 (qv a d j).natDegree<=3*max a.natDegree d.natDegree:=by
 have a0:(a*d^2).natDegree<=a.natDegree+(d^2).natDegree:=natDegree_mul_le
 have a1:(a^2*d).natDegree<=(a^2).natDegree+d.natDegree:=natDegree_mul_le
 rw[natDegree_pow] at a0 a1
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem octCof81(nf:¬(f.restrict b.sub).aAR)(R:Eight)(good:b.su81 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree<=5000000/\(H=0->P0=0/\Q0=0):=by
 intro L P0 Q0 H
 let V:=pv (p.B 0) (p.B 1)
 let W:=qv (p.B 0) (p.B 1)
 let C₀:=max (p.B 0).natDegree (p.B 1).natDegree
 have vd:∀k,(V k).natDegree<=3*C₀:=fun k=>(octSize81 _ _ k).1
 have wd:∀k,(W k).natDegree<=3*C₀:=fun k=>(octSize81 _ _ k).2
 have kd:=i9O b.k
 constructor
 ·obtain⟨z,hz,_⟩:=good 0 (.inl (by decide))
  have cd:C₀<=1000000:=(b.W60 hz).1
  have bound(v:Col)(size:∀k,(v k).natDegree<=3*C₀):
     (R.updateRow 7 v).det.natDegree<=3946848:=by
   let a:Fin 8->ℕ:=fun j=>if j=7 then 3000000 else 135264
   have h:=bG6 (R.updateRow 7 v) a (fun _=>0) (by
    intro j k
    by_cases e:j=7
    ·rw[e,Matrix.updateRow_self];simp[a];have:=size k;omega
    obtain⟨z,hz,r⟩:=good j (.inl e)
    rw[Matrix.updateRow_ne e,r]
    apply (ptd _ _ _ _ _ (b.udg hz) (b.βdg hz) (natDegree_C _) k).trans
    simp[a,e])
   norm_num[Fin.sum_univ_succ,a] at h
   exact h
  have da:=bound V vd
  have db:=bound W wd
  unfold V at da
  unfold W at db
  rw[peq] at da;rw[qeq] at db
  change P0.natDegree<=_ at da
  change Q0.natDegree<=_ at db
  apply(natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree<=b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have m:=b.octDet7 nf (R.updateRow 7 V) (R.updateRow 7 W) (b.octJs81 R good V)
    (by intro j hj;rw[Matrix.updateRow_ne hj,Matrix.updateRow_ne hj])
    (by rw[Matrix.updateRow_self];exact wd)
    (by unfold V W;rw[peq,qeq];change 524288+P0.natDegree<=Q0.natDegree;rw[eq,natDegree_mul kn az,kd])
 unfold V at m
 rw[peq] at m
 exact (az m).elim
theorem octAny81(nf:¬(f.restrict b.sub).aAR)(R:Eight)(good:b.su81 R true)(w:Fin 6->K)(hw:∀j,w j∈b.W)(nw:(b.octMat81 w).det≠0)
 (n:p.B 1≠0){v:Col}(nz:(R.updateRow 7 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*oct81.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain⟨a,c⟩:=(b.octCof81 nf R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (inj6 (b.octMat81 w) nw (cEC (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.octFill81 nf R good (w j) (hw j)
  rw[update,glE] at h
  exact i6m (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
theorem octRoot81{z:K}(hz:z∈b.W)(x:F)(ht:v4 i x b.T=0)(ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(aol i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.u7I hz x ht).2.2.2)
theorem octVals81{z:K}(hz:z∈b.W)(L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.edh z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.octRoot81 hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^3*φ D:=by
  simp only[D,Q,oct81.P,map_add,map_mul,map_pow,map_one,b0]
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
theorem octMany81(nf:¬(f.restrict b.sub).aAR)(hq:q=1\/q=2)
 (n:p.B 1≠0)(w:Fin 6->K)(hw:∀j,w j∈b.W)(nw:(b.octMat81 w).det≠0):
 ∃U⊆b.W,2600000000<=U.card/\∀z∈U,b.edh z:=by
 obtain⟨R,su,v,dv⟩:=b.octExtend81 hq w hw nw
 have hn:=b.octAny81 nf R su w hw nw n dv
 obtain⟨U,sub,sz,a⟩:=b.gaH hq _ hn (b.octCof81 nf R su).1
 refine⟨U,sub,sz,fun z hz=>b.octVals81 (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.octFill81 nf R su z (sub hz)
 rw[update,glE] at t
 exact t
