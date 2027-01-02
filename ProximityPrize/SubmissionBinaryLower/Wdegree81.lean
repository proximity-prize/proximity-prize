import ProximityPrize.SubmissionBinaryLower.FlatSmall81
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
private lemma sqd81 (p:F[X]):(p^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma even81 (p:F[X]) (n:ℕ):(p^(n*2)).derivative=0:=by
 rw[pow_mul,sqd81]
private lemma odd81 {l zz W:F[X]}(dl:l.natDegree=16)(dn:l.derivative≠0)
 (zd:zz.derivative=0)(wd:W.derivative=0):
 W.natDegree≤(zz+W*l).natDegree∧zz.natDegree≤(zz+W*l).natDegree+16:=by
 have j:=natDegree_derivative_le (zz+W*l)
 rw[derivative_add,zd,zero_add,derivative_mul,wd,zero_mul,zero_add] at j
 have b:W.natDegree≤(zz+W*l).natDegree:=by
  by_cases w:W=0
  ·simp[w]
  rw[natDegree_mul w dn] at j
  omega
 refine ⟨b,?_⟩
 have h:=natDegree_sub_le (zz+W*l) (W*l)
 rw[add_sub_cancel_right] at h
 have m:=natDegree_mul_le (p:=W) (q:=l)
 omega
private lemma fourth81 {l U V G:F[X]}(dl:l.natDegree=16)(dn:l.derivative≠0)
 (bu:Block U)(bv:Block V)(bg:Block G):
 U.natDegree≤(U*l^4+V*l^2+G).natDegree+32:=by
 obtain ⟨u,rfl⟩:=bu
 obtain ⟨v,rfl⟩:=bv
 obtain ⟨g,rfl⟩:=bg
 have e:u^32*l^4+v^32*l^2+g^32=((g^8+u^8*l)^2+v^16*l)^2:=by
  rw[CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq]
  ring
 have h:=odd81 dl dn (sqd81 (g^8+u^8*l)) (even81 v 8)
 have k:=odd81 dl dn (even81 g 4) (even81 u 4)
 norm_num at h k
 rw[e,natDegree_pow,natDegree_pow]
 have hh:=h.2
 have kk:=k.1
 omega
private lemma oddBlock81 {l y u g:F[X]}(s:Shape l y)(bu:Block u)(bg:Block g):
 u.natDegree≤(u*l^2+g).natDegree ∧
 (u*l^2+g=0→u=0∧g=0):=by
 obtain ⟨U,rfl⟩:=bu
 obtain ⟨G,rfl⟩:=bg
 have h:=u5Y s U 0 G
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,add_zero] at h
 rw[natDegree_pow]
 refine ⟨h.2.1,?_⟩
 intro z
 obtain ⟨e,_,f⟩:=h.2.2.2.2 z
 simp[e,f]
private lemma smallP81 {l y a c d f g R:F[X]}{A B:F}(s:Shape l y)
 (dn:l.derivative≠0)(an:a≠0)(fn:f≠0)
 (P:F[X])(pe:P=d^32*l^2+f^32*l+g^32+(C A*l^2+C B*l+R^32)*(a^32*l^2+c^32)):
 P≠0∧(P.natDegree+48<32*a.natDegree→ A=0∧B=0):=by
 let U:=C A*a^32
 let V:=d^32+C A*c^32+R^32*a^32
 let G:=g^32+R^32*c^32
 let M:=C B*a^32
 let L:=f^32+C B*c^32
 have ba:Block (a^32):=⟨a,rfl⟩
 have bc:Block (c^32):=⟨c,rfl⟩
 have br:Block (R^32):=⟨R,rfl⟩
 have bd:Block (d^32):=⟨d,rfl⟩
 have bf:Block (f^32):=⟨f,rfl⟩
 have bg:Block (g^32):=⟨g,rfl⟩
 have bu:Block U:=ba.sc _
 have bv:Block V:=(bd.add (bc.sc _)).add (br.mul ba)
 have fresh81_boo:Block G:=bg.add (br.mul bc)
 have bm:Block M:=ba.sc _
 have bl:Block L:=bf.add (bc.sc _)
 let t:=U*l^4+V*l^2+G
 let q:=M*l^2+L
 have ht:t.derivative=0:=by
  unfold t
  obtain⟨u,hu⟩:=bu
  obtain⟨v,hv⟩:=bv
  obtain⟨g',hg⟩:=fresh81_boo
  rw[hu,hv,hg,derivative_add,derivative_add,derivative_mul,derivative_mul,
    u0E,u0E,u0E,sqd81,show (l^4).derivative=0 from even81 l 2]
  simp
 have hq:q.derivative=0:=by
  unfold q
  obtain⟨m,hm⟩:=bm
  obtain⟨l',hl⟩:=bl
  rw[hm,hl,derivative_add,derivative_mul,u0E,u0E,sqd81]
  simp
 have p:P=t+q*l:=by unfold t q U V G M L;rw[pe];ring
 obtain ⟨d₁,d₂⟩:=odd81 s.dl dn ht hq
 rw[←p] at d₁ d₂
 have m:=oddBlock81 s bm bl
 have u:=fourth81 s.dl dn bu bv fresh81_boo
 change U.natDegree≤t.natDegree+32 at u
 have v:M.natDegree≤q.natDegree:=m.1
 have z {x:F}(e:C x*a^32=0):x=0:=C_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ an))
 constructor
 ·intro e
  have dz:=congrArg derivative p
  rw[e,derivative_zero,derivative_add,ht,derivative_mul,hq,zero_mul,zero_add,zero_add] at dz
  obtain ⟨x,t'⟩:=m.2 ((mul_eq_zero.mp dz.symm).resolve_right dn)
  unfold L at t'
  rw[z x,map_zero,zero_mul,add_zero] at t'
  exact pow_ne_zero 32 fn t'
 intro lt
 have de (x:F)(h:(C x*a^32).natDegree<32*a.natDegree):x=0:=by
  by_contra nz
  rw[natDegree_mul (C_ne_zero.mpr nz) (pow_ne_zero _ an),natDegree_pow,natDegree_C] at h
  omega
 exact ⟨de A (by change U.natDegree<_;omega),de B (by change M.natDegree<_;omega)⟩
private lemma splitw81 {l y w R:F[X]}{A B:F}(s:Shape l y)
 (eq:w=y+C A*l^2+C B*l+R^32)(dw:w.natDegree≤26):
 w.natDegree=16∨w.natDegree≤8:=by
 have b1:Block (1:F[X]):=⟨1,by simp⟩
 have bc (x:F):Block (C x):=by simpa using b1.sc x
 have bz:Block (0:F[X]):=⟨0,by simp⟩
 have hr:uok s (C s.γ*l+C s.δ*s.t):=⟨_,_,_,bc s.δ,bc s.γ,bz,by ring⟩
 have hb:uok s (C B*l+R^32):=⟨_,_,_,bz,bc B,⟨R,rfl⟩,by ring⟩
 let v:=C s.γ*l+C s.δ*s.t+C A*l^2+(C B*l+R^32)
 have hv:uok s v:=(hr.plus (hEy s (bc A))).plus hb
 have h:w=v+s.z:=by rw[eq];simp only[s.high];unfold v;ring
 have q:=hv.Tj
 have d:=s.dz
 have lz:=aJ9 (p:=v) (q:=s.z) (by omega)
 rw[←h] at lz
 omega
theorem wdegree81
 (η:BF64 →+* F) {a c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a 0 c d f g≠0)(prim:bil a 0 c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32)))
 (aIp:a.natDegree+8≤c.natDegree)
 (der:derivative (a^2*linear η aph+a*d)=0)
 (A B:F) (R w:F[X]) (r1:R.natDegree≤1)
 (eq:w=linear η akR+C A*(linear η anF)^2+C B*linear η anF+R^32)
 (ce:c=a*w^2) : w.natDegree=16:=by
 have hz:=flatSmall81 η da dc dd df dg an fn en XA dn prim top dp de eg low high
 let l:=linear η anF
 let y:=linear η akR
 let N:=a^32*l^2+c^32
 let T:=d^32*l^2+f^32*l+g^32
 let Q:=(a*y^2+c)*N^2+a*T^2
 let P:=T+(w+y)*N
 have nq:N.natDegree=32*c.natDegree:=hz.2.1
 have q:Q=0∨Q.natDegree+1600≤2*N.natDegree:=hz.2.2
 have fresh81_eqp:Q=a*P^2:=by
  unfold Q P
  rw[CharTwo.add_sq T _,mul_pow (w+y) _,CharTwo.add_sq w y]
  linear_combination N^2*ce
 have dn':l.derivative≠0:=by
  obtain ⟨x,nx,hx⟩:=u1v η
  exact hx ▸ C_ne_zero.mpr nx
 obtain ⟨pn,pb⟩:=smallP81 (unt η) dn' an fn (A:=A) (B:=B) (R:=R) (c:=c)
   (d:=d) (g:=g) P (by
    change w=y+C A*l^2+C B*l+R^32 at eq
    have h:w+y=C A*l^2+C B*l+R^32:=by
     rw[eq];ring_nf;simp[CharTwo.two_eq_zero]
    unfold P N T
    rw[h])
 rw[fresh81_eqp] at q
 have wn:w≠0:=by
  intro z
  rw[ce,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,natDegree_zero] at aIp
  omega
 have dw:c.natDegree=a.natDegree+2*w.natDegree:=by
  rw[ce,natDegree_mul an (pow_ne_zero _ wn),natDegree_pow]
 rcases splitw81 (unt η) eq (by omega) with j|j
 ·exact j
 have lt:=q.resolve_left (mul_ne_zero an (pow_ne_zero _ pn))
 rw[natDegree_mul an (pow_ne_zero _ pn),natDegree_pow] at lt
 obtain ⟨az,bz⟩:=pb (by omega)
 rw[az,bz,map_zero,zero_mul,zero_mul,add_zero,add_zero] at eq
 have dy:=(unt η).dy
 have dr:=natDegree_pow R 32
 have tmp:=aJ9 (p:=linear η akR) (q:=R^32) (by omega)
 rw[←eq] at tmp
 omega
