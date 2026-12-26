import ProximityPrize.SubmissionBinaryLower.Tower67
import ProximityPrize.SubmissionBinaryLower.Root67

set_option Elab.async false
section Batch68CubicLayer67
set_option linter.all false

section UnitSplitCubic67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
private theorem single {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1600<y.natDegree) (da:a.natDegree≤1600) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem separate {a b c d f g h x y:F[X]} (cp:IsCoprime y x) (dy:1600<y.natDegree)
 (da:a.natDegree≤1600)
 (db:b.natDegree≤1600)
 (dc:c.natDegree≤1600)
 (dd:d.natDegree≤1600)
 (df:f.natDegree≤1600)
 (dg:g.natDegree≤1600)
 (dh:h.natDegree≤1600)
 (eq:a*x^6+b*x^5*y+c*x^4*y^2+d*x^3*y^3+f*x^2*y^4+g*x*y^5+h*y^6=0):
 a=0∧b=0∧c=0∧d=0∧f=0∧g=0∧h=0:=by
 obtain ⟨za,z⟩:=single (r:=b*x^5+c*x^4*y+d*x^3*y^2+f*x^2*y^3+g*x*y^4+h*y^5) cp dy da 6 (by linear_combination eq)
 obtain ⟨zb,z⟩:=single (r:=c*x^4+d*x^3*y+f*x^2*y^2+g*x*y^3+h*y^4) cp dy db 5 (by linear_combination z)
 obtain ⟨zc,z⟩:=single (r:=d*x^3+f*x^2*y+g*x*y^2+h*y^3) cp dy dc 4 (by linear_combination z)
 obtain ⟨zd,z⟩:=single (r:=f*x^2+g*x*y+h*y^2) cp dy dd 3 (by linear_combination z)
 obtain ⟨zf,z⟩:=single (r:=g*x+h*y) cp dy df 2 (by linear_combination z)
 obtain ⟨zg,z⟩:=single (r:=h) cp dy dg 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf,zg,z⟩

theorem specialize {A B C₀ D E G H J a b c d e f g h x y:F[X]} (cp:IsCoprime y x) (high:1600<max x.natDegree y.natDegree)
 (dA:A.natDegree≤800)
 (dB:B.natDegree≤800)
 (dC₀:C₀.natDegree≤800)
 (dD:D.natDegree≤800)
 (dE:E.natDegree≤800)
 (dG:G.natDegree≤800)
 (dH:H.natDegree≤800)
 (dJ:J.natDegree≤800)
 (da:a.natDegree≤800)
 (db:b.natDegree≤800)
 (dc:c.natDegree≤800)
 (dd:d.natDegree≤800)
 (de:e.natDegree≤800)
 (df:f.natDegree≤800)
 (dg:g.natDegree≤800)
 (dh:h.natDegree≤800)
 (eq:cube A B C₀ D x y*cube e f g h x y=cube E G H J x y*cube a b c d x y) (l:F[X]):
 cube A B C₀ D l 1*cube e f g h l 1=cube E G H J l 1*cube a b c d l 1:=by
 unfold cube at *
 let q0:=(A*e)-(E*a)
 have h0:q0.natDegree≤1600:=by
  unfold q0
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA de)) (natDegree_mul_le.trans (Nat.add_le_add dE da)))
 let q1:=(A*f+B*e)-(E*b+G*a)
 have h1:q1.natDegree≤1600:=by
  unfold q1
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB de)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE db)) (natDegree_mul_le.trans (Nat.add_le_add dG da)))))
 let q2:=(A*g+B*f+C₀*e)-(E*c+G*b+H*a)
 have h2:q2.natDegree≤1600:=by
  unfold q2
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db)))) (natDegree_mul_le.trans (Nat.add_le_add dH da)))))
 let q3:=(A*h+B*g+C₀*f+D*e)-(E*d+G*c+H*b+J*a)
 have h3:q3.natDegree≤1600:=by
  unfold q3
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dh)) (natDegree_mul_le.trans (Nat.add_le_add dB dg)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df)))) (natDegree_mul_le.trans (Nat.add_le_add dD de)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dd)) (natDegree_mul_le.trans (Nat.add_le_add dG dc)))) (natDegree_mul_le.trans (Nat.add_le_add dH db)))) (natDegree_mul_le.trans (Nat.add_le_add dJ da)))))
 let q4:=(B*h+C₀*g+D*f)-(G*d+H*c+J*b)
 have h4:q4.natDegree≤1600:=by
  unfold q4
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dh)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg)))) (natDegree_mul_le.trans (Nat.add_le_add dD df)))) ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dG dd)) (natDegree_mul_le.trans (Nat.add_le_add dH dc)))) (natDegree_mul_le.trans (Nat.add_le_add dJ db)))))
 let q5:=(C₀*h+D*g)-(H*d+J*c)
 have h5:q5.natDegree≤1600:=by
  unfold q5
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dC₀ dh)) (natDegree_mul_le.trans (Nat.add_le_add dD dg)))) ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dH dd)) (natDegree_mul_le.trans (Nat.add_le_add dJ dc)))))
 let q6:=(D*h)-(J*d)
 have h6:q6.natDegree≤1600:=by
  unfold q6
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dh)) (natDegree_mul_le.trans (Nat.add_le_add dJ dd)))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0∧q5=0∧q6=0:=by
  rcases lt_max_iff.mp high with u|u
  ·obtain ⟨z6,z5,z4,z3,z2,z1,z0⟩:=separate cp.symm u h6 h5 h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4 q5 q6
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4,z5,z6⟩
  apply separate cp u h0 h1 h2 h3 h4 h5 h6
  unfold q0 q1 q2 q3 q4 q5 q6
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 unfold q5 at z5
 unfold q6 at z6
 linear_combination l^6*z0+l^5*z1+l^4*z2+l^3*z3+l^2*z4+l*z5+z6
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end EarlierProof

set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open B6407SeedResidue
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=support_pow q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=support_pow q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128∧128*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega


private theorem recover (p:F[X]):(∑i ∈ Finset.range 128,residue 128 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))

private theorem pickIndex {a b c d l:F[X]} (live:cube a b c d l 1≠0):
 ∃i:ℕ,cube (residue 128 i a) (residue 128 i b) (residue 128 i c) (residue 128 i d) l 1 ≠ 0:=by
 by_contra! h
 apply live
 have eq:=Finset.sum_eq_zero (s:=Finset.range 128) (fun i _=>h i)
 unfold cube at eq ⊢
 simp only[Finset.sum_add_distrib,←Finset.sum_mul,recover] at eq
 exact eq

private theorem project {A B C₀ D a b c d:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 128 i A=Polynomial.X^i*a^128)
 (eb:residue 128 i B=Polynomial.X^i*b^128)
 (ec:residue 128 i C₀=Polynomial.X^i*c^128)
 (ed:residue 128 i D=Polynomial.X^i*d^128):
 residue 128 i (cube A B C₀ D (p^128) (e^128))=
  Polynomial.X^i*cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128):=by
 have twice (u:F[X]):(u^128)^2=(u^2)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 have triple (u:F[X]):(u^128)^3=(u^3)^128:=by rw[←pow_mul,←pow_mul,mul_comm]
 unfold cube
 rw[residue_add,residue_add,residue_add,twice,twice e,triple,triple e,
  filterMul,filterMul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec,ed]
 ring

theorem projected [PerfectRing F 2] {A B C₀ D E G H J p e h l y:F[X]}
 (s:Basis l y)
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (dA:A.natDegree≤800)
 (dB:B.natDegree≤800)
 (dC₀:C₀.natDegree≤800)
 (dD:D.natDegree≤800)
 (dE:E.natDegree≤800)
 (dG:G.natDegree≤800)
 (dH:H.natDegree≤800)
 (dJ:J.natDegree≤800)

 (live:cube A B C₀ D l 1≠0)
 (eq:cube A B C₀ D (p^128) (e^128)*h^128+cube E G H J (p^128) (e^128)=0)
 (mix:p*cube A B C₀ D l 1=e*(y*cube A B C₀ D l 1+cube E G H J l 1)):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 obtain ⟨i,hi⟩:=pickIndex live
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨e₁,ee,de⟩:=root i E
 obtain ⟨f,ef,df⟩:=root i G
 obtain ⟨g,eg,dg⟩:=root i H
 obtain ⟨j,ej,dj⟩:=root i J

 let M:=cube (a^128) (b^128) (c^128) (d^128)
 let T:=cube (e₁^128) (f^128) (g^128) (j^128)
 have mn:M l 1 ≠ 0:=by
  rw[ea,eb,ec,ed] at hi
  intro hz
  apply hi
  unfold M cube at hz
  unfold cube
  linear_combination Polynomial.X^i*hz
 have up:M (p^128) (e^128)*h^128+T (p^128) (e^128)=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec ed,project _ _ ee ef eg ej,
    rz,mul_assoc,←mul_add] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
 have parallelEq:cube A B C₀ D l 1*T l 1=cube E G H J l 1*M l 1:=by
  unfold M T
  apply specialize cp top dA dB dC₀ dD dE dG dH dJ
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)
   (by rw[natDegree_pow];omega)

  unfold M T at up
  linear_combination cube A B C₀ D (p^128) (e^128)*up-
    cube (a^128) (b^128) (c^128) (d^128) (p^128) (e^128)*eq
 have link:p*M l 1=e*(y*M l 1+T l 1):=by
  apply mul_left_cancel₀ live
  change cube A B C₀ D l 1*_=cube A B C₀ D l 1*_
  linear_combination M l 1*mix-e*parallelEq
 exact jump s (cubeLayer s ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩)
  (cubeLayer s ⟨e₁,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨j,rfl⟩) mn en link
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end UnitSplitCubic67

section UnitCubicHeight67
section EarlierProof
set_option maxHeartbeats 4600000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem trans (a b c d l x z:F[X]):
 cube a b c d (l*z+x) z=cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) x z:=by
 have sq:(l*z+x)^2=(l*z)^2+x^2:=CharTwo.add_sq _ _
 unfold cube
 rw[pow_succ (l*z+x) 2,sq]
 ring

private theorem back (a b c d l:F[X]):
 cube a (a*l+b) (a*l^2+c) (cube a b c d l 1) l 1=d:=by
 have s:=trans a b c d l l 1
 rw[mul_one,CharTwo.add_self_eq_zero] at s
 simp only[cube,zero_pow (by decide:(3:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
  mul_zero,zero_add,one_pow,mul_one] at s
 simpa only[cube,one_pow,mul_one] using s.symm

private theorem along (a b c d u v w r x z y:F[X]):
 cube (y*a+u) (y*b+v) (y*c+w) (y*d+r) x z=y*cube a b c d x z+cube u v w r x z:=by
 unfold cube
 ring

private theorem dims {a b c d l:F[X]} (dl:l.natDegree=64)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385):
 a.natDegree≤577 ∧ (a*l+b).natDegree≤577 ∧ (a*l^2+c).natDegree≤577 ∧
 (cube a b c d l 1).natDegree≤577:=by
 have dl2:(l^2).natDegree=128:=by rw[natDegree_pow,dl]
 have dl3:(l^3).natDegree=192:=by rw[natDegree_pow,dl]
 refine ⟨by omega,?_,?_,?_⟩
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 simp only[cube,one_pow,mul_one]
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) (by omega)
 all_goals apply natDegree_mul_le.trans;omega

theorem translate [PerfectRing F 2] (η:BF64 →+* F)
 {a b c d u v w r p e:F[X]}
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1600<max (p^128).natDegree (e^128).natDegree)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385)
 (du:u.natDegree≤385) (dv:v.natDegree≤385) (dw:w.natDegree≤385) (dr:r.natDegree≤385)
 (live:d≠0)
 (eq:linear η high5*cube a b c d (linear η low5*e^128+p^128) (e^128)+
  cube u v w r (linear η low5*e^128+p^128) (e^128)=0)
 (mix:p*d=e*r):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 let l:=linear η low5
 let y:=linear η base52
 let s:=basis η
 have d1:=dims s.dl da db dc dd
 have d2:=dims s.dl du dv dw dr
 have bound {m n:F[X]} (hm:m.natDegree≤577) (hn:n.natDegree≤577):
   (y*m+n).natDegree≤800:=by
  have dy:y.natDegree=64:=linear_degree η base52 6 (by decide) (by decide +kernel)
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 apply projected (h:=linear η top52) s en cp top
   (d1.1.trans (by decide)) (d1.2.1.trans (by decide)) (d1.2.2.1.trans (by decide)) (d1.2.2.2.trans (by decide))
   (bound d1.1 d2.1) (bound d1.2.1 d2.2.1) (bound d1.2.2.1 d2.2.2.1) (bound d1.2.2.2 d2.2.2.2)
 ·rwa[back]
 ·rw[Narrow52.split η,trans,trans u v w r] at eq
  rw[along]
  unfold y
  linear_combination eq
 rw[along,back,back]
 rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact mix

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end EarlierProof

set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F]

private def band (d s n:ℕ) (x:F[X]):Prop:=
 x=0 ∨ ∃i c:ℕ,i≤n ∧ c≤385 ∧ x.natDegree=d+i*s+c

private theorem top {d s n:ℕ} (hs:385<s) {a b:F[X]}
 (ha:a=0∨∃c:ℕ,c≤385∧a.natDegree=d+(n+1)*s+c)
 (hb:band d s n b):band d s (n+1) (a+b):=by
 rcases ha with eq|⟨c,hc,ea⟩
 ·rw[eq,zero_add]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·exact .inl h
  exact .inr ⟨i,v,by omega,hv,eb⟩
 have lt:b.natDegree<a.natDegree:=by
  rw[ea,Nat.succ_mul]
  rcases hb with h|⟨i,v,hi,hv,eb⟩
  ·rw[h,natDegree_zero];omega
  have:=Nat.mul_le_mul_right s hi
  omega
 exact .inr ⟨n+1,c,le_rfl,hc,(natDegree_add_eq_left_of_natDegree_lt lt).trans ea⟩

private theorem sizes {a b c d u v:F[X]} {s:ℕ} (hs:385<s) (un:u≠0) (vn:v≠0)
 (du:u.natDegree=v.natDegree+s)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385):
 band (3*v.natDegree) s 3 (cube a b c d u v):=by
 unfold cube
 rw[add_assoc,add_assoc]
 apply top (n:=2) hs
 ·by_cases z:a=0
  ·left;rw[z,zero_mul]
  right;refine ⟨_,da,?_⟩
  rw[natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=1) hs
 ·by_cases z:b=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,db,?_⟩
  rw[natDegree_mul (mul_ne_zero z (pow_ne_zero _ un)) vn,
    natDegree_mul z (pow_ne_zero _ un),natDegree_pow];omega
 apply top (n:=0) hs
 ·by_cases z:c=0
  ·left;rw[z,zero_mul,zero_mul]
  right;refine ⟨_,dc,?_⟩
  rw[natDegree_mul (mul_ne_zero z un) (pow_ne_zero _ vn),natDegree_mul z un,natDegree_pow];omega
 by_cases z:d=0
 ·left;rw[z,zero_mul]
 right;refine ⟨0,_,le_rfl,dd,?_⟩
 rw[natDegree_mul z (pow_ne_zero _ vn),natDegree_pow];omega

private theorem clash {i m n d a b:ℕ} (hi:1 ≤ i) (ui:i≤6) (hm:m≤3) (hn:n≤3)
 (ha:a≤385) (hb:b≤385)
 (eq:16384+(d+m*(1024*i)+a)=d+n*(1024*i)+b):False:=by
 interval_cases i <;>omega

theorem avoid {a b c d A B C₀ D u v h:F[X]}
 (un:u≠0) (vn:v≠0) (cp:IsCoprime u v) (dh:h.natDegree=16384)
 (du:u.natDegree≤7040) (big:385<u.natDegree)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385)
 (dA:A.natDegree≤385) (dB:B.natDegree≤385) (dC:C₀.natDegree≤385) (dD:D.natDegree≤385)
 (live:d≠0)
 (eq:h*cube a b c d u v+cube A B C₀ D u v=0)
 (jump:∃i:ℕ,u.natDegree=v.natDegree+1024*i∧0 < i):False:=by
 obtain ⟨i,di,pos⟩:=jump
 have hz:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have nn:cube a b c d u v≠0:=by
  intro z
  unfold cube at z
  have dvd:u∣d:=(cp.pow_right (n:=3)).dvd_of_dvd_mul_right
    ⟨-(a*u^2+b*u*v+c*v^2),by linear_combination z⟩
  exact (not_le.mpr big) ((natDegree_le_of_dvd dvd live).trans dd)
 have zz:cube A B C₀ D u v≠0:=by
  intro z
  rw[z,add_zero] at eq
  exact mul_ne_zero hz nn eq
 obtain ⟨m,aa,hm,ha,ta⟩:=(sizes (by omega:385<1024*i) un vn di da db dc dd).resolve_left nn
 obtain ⟨n,bb,hn,hb,tb⟩:=(sizes (by omega:385<1024*i) un vn di dA dB dC dD).resolve_left zz
 have rel:=congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left eq)
 rw[natDegree_mul hz nn,natDegree_neg,dh,ta,tb] at rel
 exact clash pos (by omega) hm hn ha hb rel

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end UnitCubicHeight67

section UnitCubicLayer67
section EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 8600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open scoped Classical BigOperators
open J65
private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:385<u.natDegree) (db:b.natDegree≤385) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem gap66 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree≤16383)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem separate66 {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:385<u.natDegree) (db:b.natDegree≤385) (dc:c.natDegree≤385)
 (eq:form65 a b c u v=0):a=0∧b=0∧c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩


theorem obstruction [PerfectRing F 2] (η:BF64 →+* F) {S:Source F}
 {p a b c d A B C₀ D:F[X]} (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤7040)
 (da:a.natDegree≤385) (db:b.natDegree≤385) (dc:c.natDegree≤385) (dd:d.natDegree≤385)
 (dA:A.natDegree≤385) (dB:B.natDegree≤385) (dC:C₀.natDegree≤385) (dD:D.natDegree≤385)
 (eq:linear η high5*cube a b c d S.U (S.e^S.ℓ)+cube A B C₀ D S.U (S.e^S.ℓ)=0)
 (mix:p*d=S.e*D):
 a=0∧b=0∧c=0∧d=0∧A=0∧B=0∧C₀=0∧D=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=linear_degree η high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 change h*cube a b c d u v+cube A B C₀ D u v=0 at eq
 by_cases z:d=0
 ·have zD:D=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*form65 a b c u v+form65 A B C₀ u v=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold cube at eq
   unfold form65
   rw[z,zD] at eq
   linear_combination eq
  have cap:(form65 A B C₀ u v).natDegree≤16383:=by
   have su:u.natDegree≤7040:=hi
   have sv:v.natDegree≤7040:=by omega
   unfold form65
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have hh:(B*u).natDegree≤B.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap66 dh cap rel
  obtain ⟨aa,bb,cc⟩:=separate66 f.un f.redU (by omega) db dc ab
  obtain ⟨xx,yy,zz⟩:=separate66 f.un f.redU (by omega) dB dC de
  exact ⟨aa,bb,cc,z,xx,yy,zz,zD⟩
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1600<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply avoid f.un vn f.redU dh hi (by omega) da db dc dd dA dB dC dD z eq
 have tr:linear η high5*cube a b c d (linear η low5*S.e^128+p^128) (S.e^128)+
   cube A B C₀ D (linear η low5*S.e^128+p^128) (S.e^128)=0:=by
  unfold u v at eq
  rwa[f.eu,f.len] at eq
 obtain ⟨i,di,pos⟩:=translate η f.en cp top da db dc dd dA dB dC dD z tr mix
 exact ⟨i,by omega,pos⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
end EarlierProof

set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


open B6444Field R67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high5
local notation "loK" => linear ηK low5
private theorem vanishCubic67 (f:Frame S 128 16384 hiK loK p)
 (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤7040)
 (cc:max S.e.natDegree p.natDegree≤55)
 {B:ℕ} (cheap:55+385≤B) (no:¬Witness S B)

 (w:Fin 4→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤385)
 (eq:(∑j:Fin 4,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(3-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 4,(w j true+hiK*w j false)*v^j.val*S.U^(3-j.val))=0 at eq
 rw[Fin.sum_univ_four] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^3+
  (w 1 true+hiK*w 1 false)*v^1*S.U^2+(w 2 true+hiK*w 2 false)*v^2*S.U^1+
  (w 3 true+hiK*w 3 false)*v^3*S.U^0=0 at eq
 have div:S.U∣w 3 true+hiK*w 3 false:=by
  apply (f.redU.pow_right (n:=3)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U^2+(w 1 true+hiK*w 1 false)*v*S.U+
   (w 2 true+hiK*w 2 false)*v^2),?_⟩
  change _*v^3=_
  linear_combination eq
 have mix:p*w 3 false=S.e*w 3 true:=by
  let a:=w 3 true
  let b:=w 3 false
  have da:=dw 3 true
  have db:=dw 3 false
  change a.natDegree≤385 at da
  change b.natDegree≤385 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm

 have rel:hiK*cube (w 0 false) (w 1 false) (w 2 false) (w 3 false) S.U v+
   cube (w 0 true) (w 1 true) (w 2 true) (w 3 true) S.U v=0:=by
  unfold cube
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩:=obstruction ηK f lo hi
   (dw 0 false) (dw 1 false) (dw 2 false) (dw 3 false)
   (dw 0 true) (dw 1 true) (dw 2 true) (dw 3 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z4
 ·exact z1
 ·exact z5
 ·exact z2
 ·exact z6
 ·exact z3
 ·exact z7

theorem Frame.cubic67 (f:Frame S 128 16384 hiK loK p)
 (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤7040)
 (k n c r B:ℕ) (ek:k≤385) (ene:n=3) (ec:c≤55)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:55+385≤B) (pos:0<r) (low:r≤128)
 (high:16384+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=16384:=linear_degree ηK high5 14 degreeCheck67high5.1 degreeCheck67high5.2
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤16384+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤16384:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤16384+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=vanishCubic67 f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitCubicLayer67
end Batch68CubicLayer67

section Batch68JointSixteen65
set_option linter.all false

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Field
open Polynomial B6401Params
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def high4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,1]
private theorem row_eq4:row21=plus low4 (shift 6 high4):=by decide +kernel
theorem split4:Ndom=linear emb low4+(linear emb high4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,row_eq4,lplus,lshift,subDomPoly_21] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.B6444Field

namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
/-- In the middle degree interval at height sixteen, the first cut leaves
    space for a second interpolation on the same set of common roots. -/
theorem middleSixteen65 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (U.natDegree:ℤ)≤18560 ∨ 27000≤(U.natDegree:ℤ) ∨
   4*Mass (A.secondG B) U sites≤3*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,_,bound⟩:=prepareFresh64 A B 4 J e jn en gd ed num sites low4 high4 32768
   (by decide) (linear_degree emb low4 5 (by decide) (by decide +kernel)) B6444Field.split4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases small:S.U.natDegree≤18560
 ·left;omega
 right
 by_cases large:27000≤S.U.natDegree
 ·left;omega
 right
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hd:(linear emb high4).natDegree=32768:=linear_degree emb high4 15 (by decide) (by decide +kernel)
 let M:=(34034+S.U.natDegree)/3
 have first:=f.splitCut63 hd 1 422 1266 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
 let B0:=(33768+45*S.U.natDegree)/64
 have second:=f.layer64 sep hd (f.witness first) 422 1000 45 64 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
 have pay:=bound B0 second
 unfold B0 at pay
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end Batch68JointSixteen65

section Batch68JAffine53
set_option linter.all false

set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Affine53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
variable {P:ℕ} {h l:F[X]}
private theorem four_normalize (f:Frame S P D h l p) (e0:S.e.natDegree=0) (miss:p.coeff 3=0) :
  ∃ q:F[X],q.natDegree≤ p.natDegree ∧
   (h+q).natDegree=S.J.natDegree∧(l+q^P).natDegree=S.U.natDegree ∧
   Universal S 1 (h+q)∧Universal S 1 (l+q^P)∧q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[←eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[←aa,natDegree_C_mul zn],
  by rw[←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_,by simp[q,coeff_C_mul,miss]⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
private theorem four_rank (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0)
  (small:2^b*p.natDegree<2^s)
  (top1:2^a*S.U.natDegree≤2^(k+m)) (top2:2^b*S.J.natDegree≤2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) → List BF64)
  (len:∀ i,s+(w i).length≤j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=four_normalize f e0 miss
 have sq:Sparse q:=by
  intro n pos nc
  have tn: n≤4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact False.elim (nc qeq)
  ·exact ⟨2,rfl⟩
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((sparse_linear η lo).add (sq.twist j)).twist _
  ·exact ((sparse_linear η hi).add sq).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ a by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ b by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,←linear_shift]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=support_pow _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,←linear_shift]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val≤ b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def decoder72:Ix→List BF64:=
 Sum.elim ![[elt 4484140512773743042,elt 11019003446314711748,elt 11474893901739417222,elt 4592802528464326532,elt 575297296041717465,elt 11606435768587179088],[elt 5069854550960801788,elt 11056395828453456971,elt 6978550393047929951,elt 15083485153424511890,elt 5596783225622312916,elt 17130020895964281855],[elt 17013172287378878214,elt 8726590913316251093,elt 8899563601372593233,elt 4422803707134437194,elt 4919705436184828084,elt 12660926662767464806],[elt 7960768121735471064,elt 9174373127164473427,elt 11698955081846743912,elt 16830891607133168172,elt 8098643594530148623,elt 5822805944840499147]]
  ![[elt 11370794385020507288,elt 5848357017437396254,elt 7120604203648230154,elt 10699246508499918709,elt 15703462115485534240,elt 16083429801790702976],[elt 5823865400678720030,elt 17309659548417394329,elt 14508690096152417533,elt 15773013628286015220,elt 15890901953865735832,elt 11808140000249725071]]
private def col72_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem colEq72_0:labels 3 1 low7 high7 (Sum.inl 0)=col72_0:=by decide +kernel
private def col72_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem colEq72_1:labels 3 1 low7 high7 (Sum.inl 1)=col72_1:=by decide +kernel
private def col72_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem colEq72_2:labels 3 1 low7 high7 (Sum.inl 2)=col72_2:=by decide +kernel
private def col72_3:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840]
private theorem colEq72_3:labels 3 1 low7 high7 (Sum.inl 3)=col72_3:=by decide +kernel
private def col72_4:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq72_4:labels 3 1 low7 high7 (Sum.inr 0)=col72_4:=by decide +kernel
private def col72_5:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq72_5:labels 3 1 low7 high7 (Sum.inr 1)=col72_5:=by decide +kernel
private theorem row72_0:∀ t:Ix,dot 3 (decoder72 (Sum.inl 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_1:∀ t:Ix,dot 3 (decoder72 (Sum.inl 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_2:∀ t:Ix,dot 3 (decoder72 (Sum.inl 2)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_3:∀ t:Ix,dot 3 (decoder72 (Sum.inl 3)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_4:∀ t:Ix,dot 3 (decoder72 (Sum.inr 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
private theorem row72_5:∀ t:Ix,dot 3 (decoder72 (Sum.inr 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq72_0];decide +kernel
 ·erw[colEq72_1];decide +kernel
 ·erw[colEq72_2];decide +kernel
 ·erw[colEq72_3];decide +kernel
 ·erw[colEq72_4];decide +kernel
 ·erw[colEq72_5];decide +kernel
theorem rank72 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low7 high7 3 1 8 5 3 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder72
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row72_0
 ·exact row72_1
 ·exact row72_2
 ·exact row72_3
 ·exact row72_4
 ·exact row72_5
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def decoder82:Ix→List BF64:=
 Sum.elim ![[elt 5849802263833343786,elt 10241051082440116603,elt 9899571926773678717,elt 13290598168398527740,elt 12580852015109899118,elt 12070598949330898570],[elt 10090373176841441181,elt 12629510820501886547,elt 1617146457627576470,elt 2486309902922901480,elt 11273724950238368241,elt 11383021428616747799],[elt 10717902161105147872,elt 16450148077573577333,elt 2035396617818921125,elt 302741795305337271,elt 666531194222047216,elt 4975700188900284683]]
  ![[elt 13749650252719763435,elt 3082056269119695510,elt 15340129586819007308,elt 8091957543789279813,elt 8514302848195630614,elt 12081599063993206861],[elt 10307542972758182643,elt 15496651978797845121,elt 9141247024110447899,elt 10805731811449683198,elt 15228234944993218053,elt 1830767709786688498],[elt 17060135437099250691,elt 8546171806301071673,elt 12994416035417290752,elt 5349720407943126107,elt 12864929311080528048,elt 4504380010288028271]]
private def col82_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem colEq82_0:labels 2 2 low8 high8 (Sum.inl 0)=col82_0:=by decide +kernel
private def col82_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem colEq82_1:labels 2 2 low8 high8 (Sum.inl 1)=col82_1:=by decide +kernel
private def col82_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem colEq82_2:labels 2 2 low8 high8 (Sum.inl 2)=col82_2:=by decide +kernel
private def col82_3:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem colEq82_3:labels 2 2 low8 high8 (Sum.inr 0)=col82_3:=by decide +kernel
private def col82_4:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq82_4:labels 2 2 low8 high8 (Sum.inr 1)=col82_4:=by decide +kernel
private def col82_5:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq82_5:labels 2 2 low8 high8 (Sum.inr 2)=col82_5:=by decide +kernel
private theorem row82_0:∀ t:Ix,dot 4 (decoder82 (Sum.inl 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_1:∀ t:Ix,dot 4 (decoder82 (Sum.inl 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_2:∀ t:Ix,dot 4 (decoder82 (Sum.inl 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_3:∀ t:Ix,dot 4 (decoder82 (Sum.inr 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_4:∀ t:Ix,dot 4 (decoder82 (Sum.inr 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
private theorem row82_5:∀ t:Ix,dot 4 (decoder82 (Sum.inr 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq82_0];decide +kernel
 ·erw[colEq82_1];decide +kernel
 ·erw[colEq82_2];decide +kernel
 ·erw[colEq82_3];decide +kernel
 ·erw[colEq82_4];decide +kernel
 ·erw[colEq82_5];decide +kernel
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low8 high8 2 2 8 5 4 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder82
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row82_0
 ·exact row82_1
 ·exact row82_2
 ·exact row82_3
 ·exact row82_4
 ·exact row82_5
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def decoder91:Ix→List BF64:=
 Sum.elim ![[elt 3690567799491595744,elt 12579913165045486911,elt 7659881544491538515,elt 7969475100760793374,elt 11800212921961491651,elt 11408122756081771715,elt 2989469061241671850],[elt 11525591848393748723,elt 9519549576886704336,elt 4934133433850885392,elt 7716485378500346681,elt 6236162608959359747,elt 948174294202473944,elt 2013551018854598472],[elt 7760765532189594205,elt 11698525576379271572,elt 18058070288710113541,elt 6407640418712142404,elt 7664732091493413869,elt 8834234133943600231,elt 8595688034444051063]]
  ![[elt 3515089648967395780,elt 12918426265863888898,elt 316766108523097807,elt 5209281810017530047,elt 13416783356263886300,elt 5331309237202094332,elt 15281596770130371558],[elt 109303430355282122,elt 4472436182542379515,elt 13999361575485114702,elt 5922661422048535965,elt 11526672193649805324,elt 18056866548035667843,elt 13446185235958954578],[elt 1775659534597002222,elt 10277851827941605538,elt 2895955832529601838,elt 7157005712837390206,elt 6604101962169377402,elt 15126266576201752778,elt 11014273092827074077],[elt 13215949412165549161,elt 6066771125271579863,elt 11467034041485594157,elt 10304040030074613595,elt 9432373572555118097,elt 13599203587847518430,elt 11122387377283727815]]
private def col91_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859]
private theorem colEq91_0:labels 2 3 low9 high9 (Sum.inl 0)=col91_0:=by decide +kernel
private def col91_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846,elt 12666161745327777090]
private theorem colEq91_1:labels 2 3 low9 high9 (Sum.inl 1)=col91_1:=by decide +kernel
private def col91_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980,elt 18104793562557845593]
private theorem colEq91_2:labels 2 3 low9 high9 (Sum.inl 2)=col91_2:=by decide +kernel
private def col91_3:List BF64:=[elt 12238678262416052052,elt 4434217453538490520,elt 14863800344385871798,elt 831718630394178969,elt 15588305590881227224,elt 14402229958428825785,elt 6916148002011163310,elt 13931752214822562026,elt 868989363384747198,elt 6105703808822424813,elt 1]
private theorem colEq91_3:labels 2 3 low9 high9 (Sum.inr 0)=col91_3:=by decide +kernel
private def col91_4:List BF64:=[0,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem colEq91_4:labels 2 3 low9 high9 (Sum.inr 1)=col91_4:=by decide +kernel
private def col91_5:List BF64:=[0,0,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq91_5:labels 2 3 low9 high9 (Sum.inr 2)=col91_5:=by decide +kernel
private def col91_6:List BF64:=[0,0,0,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq91_6:labels 2 3 low9 high9 (Sum.inr 3)=col91_6:=by decide +kernel
private theorem row91_0:∀ t:Ix,dot 4 (decoder91 (Sum.inl 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_1:∀ t:Ix,dot 4 (decoder91 (Sum.inl 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_2:∀ t:Ix,dot 4 (decoder91 (Sum.inl 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_3:∀ t:Ix,dot 4 (decoder91 (Sum.inr 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_4:∀ t:Ix,dot 4 (decoder91 (Sum.inr 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_5:∀ t:Ix,dot 4 (decoder91 (Sum.inr 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
private theorem row91_6:∀ t:Ix,dot 4 (decoder91 (Sum.inr 3)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq91_0];decide +kernel
 ·erw[colEq91_1];decide +kernel
 ·erw[colEq91_2];decide +kernel
 ·erw[colEq91_3];decide +kernel
 ·erw[colEq91_4];decide +kernel
 ·erw[colEq91_5];decide +kernel
 ·erw[colEq91_6];decide +kernel
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply affine_rank η low9 high9 2 3 7 6 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) decoder91
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row91_0
 ·exact row91_1
 ·exact row91_2
 ·exact row91_3
 ·exact row91_4
 ·exact row91_5
 ·exact row91_6
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def decoder74:Ix→List BF64:=
 Sum.elim ![[elt 15590375440546575243,elt 11061079570339879819,elt 17575463203400170066,elt 17989347811752876483,elt 1240116146800813610],[elt 18302411843839123562,elt 13457851698627948697,elt 2528664626344610688,elt 14627511806769980494,elt 11443505476673280392],[elt 603471950393575008,elt 2626520322407540352,elt 8819308331572773124,elt 5407446235289193967,elt 18127624859897612330]]
  ![[elt 15724689927439780153,elt 14240732063397884009,elt 10710617965278899231,elt 2596131722014713853,elt 14406353799947806833],[elt 12336734879877133490,elt 9414584303319772373,elt 13235702954534963763,elt 10622096393688228795,elt 8286282506027453661]]
private def col74_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem colEq74_0:labels 2 1 low7 high7 (Sum.inl 0)=col74_0:=by decide +kernel
private def col74_1:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem colEq74_1:labels 2 1 low7 high7 (Sum.inl 1)=col74_1:=by decide +kernel
private def col74_2:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem colEq74_2:labels 2 1 low7 high7 (Sum.inl 2)=col74_2:=by decide +kernel
private def col74_3:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq74_3:labels 2 1 low7 high7 (Sum.inr 0)=col74_3:=by decide +kernel
private def col74_4:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem colEq74_4:labels 2 1 low7 high7 (Sum.inr 1)=col74_4:=by decide +kernel
private theorem row74_0:∀ t:Ix,dot 4 (decoder74 (Sum.inl 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_1:∀ t:Ix,dot 4 (decoder74 (Sum.inl 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_2:∀ t:Ix,dot 4 (decoder74 (Sum.inl 2)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_3:∀ t:Ix,dot 4 (decoder74 (Sum.inr 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
private theorem row74_4:∀ t:Ix,dot 4 (decoder74 (Sum.inr 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq74_0];decide +kernel
 ·erw[colEq74_1];decide +kernel
 ·erw[colEq74_2];decide +kernel
 ·erw[colEq74_3];decide +kernel
 ·erw[colEq74_4];decide +kernel
theorem rank74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low7 high7 2 1 9 4 4 9 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) decoder74
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row74_0
 ·exact row74_1
 ·exact row74_2
 ·exact row74_3
 ·exact row74_4
end
section
local notation "Ix" => Fin 1 ⊕ Fin 2
private def decoder84:Ix→List BF64:=
 Sum.elim ![[elt 16845391690201822609,elt 14331655508359279045,elt 5758612205150323227]]
  ![[elt 5556975939496319386,elt 3758775734030468808,elt 9248366225495670552],[elt 1006947524066548213,elt 7427305081586033562,elt 7932480707687552816]]
private def col84_0:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem colEq84_0:labels 0 1 low8 high8 (Sum.inl 0)=col84_0:=by decide +kernel
private def col84_1:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem colEq84_1:labels 0 1 low8 high8 (Sum.inr 0)=col84_1:=by decide +kernel
private def col84_2:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem colEq84_2:labels 0 1 low8 high8 (Sum.inr 1)=col84_2:=by decide +kernel
private theorem row84_0:∀ t:Ix,dot 7 (decoder84 (Sum.inl 0)) (labels 0 1 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84_0];decide +kernel
 ·erw[colEq84_1];decide +kernel
 ·erw[colEq84_2];decide +kernel
private theorem row84_1:∀ t:Ix,dot 7 (decoder84 (Sum.inr 0)) (labels 0 1 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84_0];decide +kernel
 ·erw[colEq84_1];decide +kernel
 ·erw[colEq84_2];decide +kernel
private theorem row84_2:∀ t:Ix,dot 7 (decoder84 (Sum.inr 1)) (labels 0 1 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[colEq84_0];decide +kernel
 ·erw[colEq84_1];decide +kernel
 ·erw[colEq84_2];decide +kernel
theorem rank84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 1024:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low8 high8 0 1 10 2 7 10 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) decoder84
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row84_0
 ·exact row84_1
 ·exact row84_2
end
end Affine53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end Batch68JAffine53
