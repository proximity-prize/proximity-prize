import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.ZSmallPrice63
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
set_option Elab.async false
set_option linter.all false
section Z45StrongRoomGeometry
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
open ProximityPrize.SubmissionBinaryLower
open uqc ubQ umy
namespace ProximityPrize.SubmissionBinaryLower.ujy
theorem ico(a j h d r n m v u w p:ℕ)
    (nn:n<=1)(mm:m<=1)(vv:v<=1)(tr:v=1->16<=h)(trJ:v=1->16<=j)
    (aRY:2*a+10*u+j=5*w+12*n+8*m)(four:j%4=0)(dev:d%2=0)
    (alW:a<=n+m+h)(other:m=0->h=0->cMG a j)
    (slim:n=0->m=0->h=1->0<j->a=0)
    (der:h+m<=d+1)
    (unit:m=0->h<=1->0<j->d=0)
    (hi:p<=4\/p=8\/p=16)(div:d=0->(p=8->8∣j)/\(p=16->16∣j))(extra:p=16->d≠2)
    (direct:h+m<d->j=h+m)(Di:j+d<=r+p):
    20*j+1320*v<=160*n+320*m+80*h+25*r:=by
  have ph:p<=16:=by clear*-hi;omega
  by_cases hv:v=1
  · have ht:=tr hv
    have hj:=trJ hv
    clear*-ht hj hv Di ph der dev
    omega
  have vz:v=0:=by omega
  by_cases met:m=1
  · clear*-ph Di met vz
    omega
  have m0:m=0:=by omega
  by_cases jp:j=0
  ·simp [jp,vz]
  have pos:0<j:=by omega
  by_cases h0:h=0
  · have hd:=unit m0 (by omega) pos
    obtain⟨d8,d16⟩:=div hd
    rcases other m0 h0 with ne|⟨dv,q,eq⟩
    · clear*-ne alW four nn m0 h0 pos
      omega
    have a0:a=0:=by omega
    clear*-vz hi a0 eq d8 d16 Di pos
    rcases hi with hp|hp|hp
    ·omega
    · have h8:=d8 hp
      omega
    · have Cl:=d16 hp
      omega
  by_cases h1:h=1
  · have hd:=unit m0 (by omega) pos
    obtain⟨d8,d16⟩:=div hd
    have a0:=fun e=>slim e m0 h1 pos
    clear*-vz aRY nn h1 m0 hi a0 d8 d16 Di four pos alW
    rcases hi with hp|hp|hp
    ·omega
    · have h8:=d8 hp
      by_cases hn:n=0
      ·have:=a0 hn;omega
      omega
    · have Cl:=d16 hp
      by_cases hn:n=0
      ·have:=a0 hn;omega
      omega
  by_cases dt:h+m<d
  · have hd:=direct dt
    clear*-hd m0 vz
    omega
  clear*-dt m0 vz h0 h1 hi extra Di der dev
  by_cases hp:p=16
  · have:=extra hp
    omega
  omega
open Polynomial Fq DE ufC
open scoped BigOperators Classical
local notation (priority:=high) "X" => Polynomial.X
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open ubQ
private theorem nqz{F:Type*} [Field F] [CharP F 2]{J D:F[X]}{x:F}
  (jn:J≠0)(dn:D≠0)(four:4∣J.rootMultiplicity x)(hz:Ny 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply(rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold Ny at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:Ny 2 D U=0:=by
  unfold Ny
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem nqA(P:F[X])(x:F)(pn:P≠0)(zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
theorem ibR[IsAlgClosed F](a M J B H W:F[X])(μ:F)(s₀ s tr:Finset F)
  (hn:H≠0)(bn:B≠0)(jn:J≠0)(dn:B.derivative≠0)(mn:μ≠0)
  (eq:J=M*B.derivative+C μ*B)(jd:J.derivative=0)(bo:B=H*uhp s)
  (aRY:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣J.rootMultiplicity x)
  (hit:∀ x∈tr,16<=H.rootMultiplicity x)(domain:∀ x∈tr,M.eval x=0)
  (alW: ∀ x,a.rootMultiplicity x<=H.rootMultiplicity x+(if x∈s₀ then 1 else 0)+(if x∈s then 1 else 0))
  (clean:∀ x∈s,H.rootMultiplicity x=0->0<a.rootMultiplicity x)
  (other:∀ x∉s,H.rootMultiplicity x=0->cMG (a.rootMultiplicity x) (J.rootMultiplicity x))
  (slim:∀ x∉s₀,x∉s->H.rootMultiplicity x=1->0<J.rootMultiplicity x->a.rootMultiplicity x=0)
  (k:ℕ)(low:k<5)(nz:Ny (2^k) J B.derivative≠0)
  (van:∀ i,i<k->Ny (2^i) J B.derivative=0):
  20*J.natDegree+1320*tr.card<=160*s₀.card+320*s.card+80*H.natDegree+
    25*(Ny (2^k) J B.derivative).natDegree:=by
 let roots:=J.roots.toFinset∪tr
 let num (S:Finset F)(x:F):ℕ:=if x∈S then 1 else 0
 have numle (S:Finset F)(x:F):num S x<=1:=by unfold num;split<;>decide
 have pt (x:F)(_:x∈roots):20*J.rootMultiplicity x+1320*num tr x<=
    160*num s₀ x+320*num s x+80*H.rootMultiplicity x+
    25*(Ny (2^k) J B.derivative).rootMultiplicity x:=by
  have bv:B.rootMultiplicity x=H.rootMultiplicity x+num s x:=by
   rw[bo,rootMultiplicity_mul (mul_ne_zero hn (ulM _)),uqa]
  have d:=u6n B x dn
  have o:2^k<=4\/2^k=8\/2^k=16:=by interval_cases k<;>decide
  refine ico (a.rootMultiplicity x) (J.rootMultiplicity x) (H.rootMultiplicity x) (B.derivative.rootMultiplicity x)
    ((Ny (2^k) J B.derivative).rootMultiplicity x) (num s₀ x) (num s x) (num tr x)
    (M.rootMultiplicity x) (W.rootMultiplicity x) (2^k) (numle _ x) (numle _ x) (numle _ x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ?_ ?_ ?_ (i4u x _ _ _ nz)
  ·intro hx;exact hit x (by simpa [num] using hx)
  ·intro hx
   have mem:x∈tr:=by simpa [num] using hx
   have hh:=hit x mem
   have lowB:16<=B.rootMultiplicity x:=by omega
   have bxC:15<=B.derivative.rootMultiplicity x:=by omega
   rw[le_rootMultiplicity_iff jn,eq]
   apply dvd_add
   ·rw[show (16:ℕ)=1+15 by decide,pow_add,pow_one]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (domain x mem)) ((le_rootMultiplicity_iff dn).mp bxC)
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp lowB) _
  ·have e:=aRY x
   unfold num
   split_ifs at *<;>exact e
  ·exact Nat.mod_eq_zero_of_dvd (four x)
  ·by_contra odd
   exact(hC4 B.derivative x dn (by omega)).1 (dqQ B)
  ·simpa only [num,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using alW x
  ·intro hx;exact other x (by simpa [num] using hx)
  ·intro h₀ h₁
   exact slim x (by simpa [num] using h₀) (by simpa [num] using h₁)
  ·omega
  ·intro hm h0 hp
   by_contra hh
   have dz:B.derivative.eval x=0:=(rootMultiplicity_pos dn).mp (Nat.pos_of_ne_zero hh)
   have z:J.eval x=0:=(rootMultiplicity_pos jn).mp hp
   rw[eq,eval_add,eval_mul,eval_mul,dz,mul_zero,zero_add,eval_C] at z
   have be:B.IsRoot x:=(mul_eq_zero.mp z).resolve_left mn
   have pr:=(rootMultiplicity_pos bn).mpr be
   exact drJ B x bn (by omega) dz
  ·intro dz
   have v:=ekR x J B.derivative jn (nqA _ x dn dz) k van
   exact⟨fun e=>e ▸ v,fun e=>e ▸ v⟩
  ·intro hp he
   have kk:1<k:=by by_contra! h;interval_cases k<;>norm_num at hp
   exact nqz jn dn (four x) (van 1 kk) he
  ·intro hd
   let N:=B.rootMultiplicity x
   have un:=mul_ne_zero (C_ne_zero.mpr mn) bn
   have ev:(C μ*B).rootMultiplicity x=N:=by
    rw[rootMultiplicity_mul un,rootMultiplicity_C,zero_add]
   have d0:(X-C x)^(N+1)∣M*B.derivative:=dvd_mul_of_dvd_right
     ((le_rootMultiplicity_iff dn).mp (by unfold N;omega)) _
   have le:N<=J.rootMultiplicity x:=by
    rw[le_rootMultiplicity_iff jn,eq]
    exact dvd_add ((pow_dvd_pow _ (by omega:N<=N+1)).trans d0)
      ((le_rootMultiplicity_iff un).mp ev.ge)
   by_contra ne
   have high:(X-C x)^(N+1)∣J:=(le_rootMultiplicity_iff jn).mp (by unfold N at *;omega)
   rw[eq] at high
   have a4F:=dvd_sub high d0
   rw[add_sub_cancel_left] at a4F
   have:=(le_rootMultiplicity_iff un).mpr a4F
   omega
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 have count (S:Finset F):(∑ x∈roots,num S x)=(roots∩S).card:=by
  unfold num
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_one]
 rw[count,count,count,Finset.inter_eq_right.mpr (show tr⊆roots from Finset.subset_union_right),
  ubQ.ujo J roots Finset.subset_union_left] at h
 have a1:=ubQ.uj9 a roots
 have a2:=ubQ.uj9 H roots
 have a3:=ubQ.uj9 (Ny (2^k) J B.derivative) roots
 have a4:=Finset.card_le_card (show roots∩s₀⊆s₀ from Finset.inter_subset_right)
 have a5:=Finset.card_le_card (show roots∩s⊆s from Finset.inter_subset_right)
 omega
private theorem m98(j k:ℕ)(lo:5<=k)(hi:k<8)(dj:2^k∣j)(cl:cph 1 j):2^k+64<=j:=by
 obtain⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
private lemma jet32 (x:F) (B J:F[X]) (bb:B.eval x=0) (jr:(X-C x)^16∣J):
  (X-C x)^32∣B^16*Ny 16 J B.derivative+B.derivative^17*J:=by
 obtain⟨V,b⟩:=dvd_iff_isRoot.mpr (show IsRoot B x from bb)
 obtain⟨U,j⟩:=jr
 let P:=X-C x
 have pd:P.derivative=1:=by simp[P]
 have d:B.derivative=V+P*V.derivative:=by
  rw[b,derivative_mul]
  change P.derivative*V+P*V.derivative=_
  rw[pd,one_mul]
 have dh:B.derivative^16=V^16+P^16*V.derivative^16:=by
  rw[d,show 16=2^4 by rfl,add_pow_char_pow _ _ 2 4,mul_pow]
 have jh:hasseDeriv 16 J=P^16*hasseDeriv 16 U+U:=by
  have hc:=u2a P U 4 16 (by decide)
  rw[if_pos (by decide),pd,one_pow,one_mul] at hc
  rw[j]
  exact hc
 have bh:B^16=P^16*V^16:=by rw[b,mul_pow]
 let D:=B.derivative
 refine⟨V^16*(D*hasseDeriv 16 U+U*hasseDeriv 16 D)+D*V.derivative^16*U,?_⟩
 unfold Ny
 rw[bh,jh,pow_succ B.derivative 16,dh,j]
 have c:=CharTwo.add_self_eq_zero (P^16*V^16*D*U)
 change P^16*V^16*(D*(P^16*hasseDeriv 16 U+U)+P^16*U*hasseDeriv 16 D)+
  (V^16+P^16*V.derivative^16)*D*(P^16*U)=P^32*_
 linear_combination c

theorem iee[IsAlgClosed F](MS:ec4 F)
  (M a H W:F[X])(μ:F)(s₀ s:Finset F)(h:ℕ)
  (mn:M≠0)(hn:H≠0)(nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 -> ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree<=h)
  (alW:(H*uhp s).derivative≠0 -> ∀ x,a.rootMultiplicity x<=H.rootMultiplicity x+(if x∈s₀ then 1 else 0)+(if x∈s then 1 else 0))
  (η:BF64 →+* F)(R:Finset F)(ex v off:ℕ)
  (dirty:Ny 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0 ->
    ∀ x∈s,x∉R->4<=(H*uhp s).rootMultiplicity x)
  (split:M=linear η Ih+(linear η FY)^(2^8))
  (deg:M.natDegree=2097152)(small:s.card+h<=424000)
  (room:160*s₀.card+350*s.card+110*h<20*M.natDegree+1320*v ∨
    1580*s₀.card+3025*s.card+985*h<367001800+10560*v ∨
    (2720*s₀.card+5950*s.card+1870*h<723517440+22440*v ∧
    1080*s₀.card+698*s.card+650*h<96469712+2048*v+256*ex+512*off))
  (cash:8*W.natDegree+12*s₀.card+7*s.card<=8*a.natDegree+33554400+h+2097176)
  (exc:Finset F)(eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off<=2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (avK:Ny 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0->
   3*s.card+2*ex+16*v+4*off<=3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F)(cnt:triples.card=v)(dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16<=H.rootMultiplicity x)
  (outside:Finset F)(count:outside.card=off)(away:Disjoint ((s∪exc)∪triples) outside)
  (hit4:∀ x∈outside,4<=H.rootMultiplicity x)
  (aRY:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*uhp s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣(M*(H*uhp s)).derivative.rootMultiplicity x)
  (ones:∀ x∈s,H.rootMultiplicity x=0->a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s->H.rootMultiplicity x=1->0<(M*(H*uhp s)).derivative.rootMultiplicity x->a.rootMultiplicity x=0)
  (hit: ∀ x∈R,M.eval x=0/\(H*uhp s).eval x=0/\(H*uhp s).derivative.eval x≠0)
  (sepExc:Disjoint s exc)(sepTriple:Disjoint exc triples)(disExcR:Disjoint exc R)
  (support:∀ x,(H*uhp s).eval x=0->(H*uhp s).derivative.eval x≠0->M.eval x=0)
  (domain:∀ x∈(s∪exc)∪triples,M.eval x=0)
  (first: ∀ x∈s∪exc,x∉R->(H*uhp s).eval x=0/\(H*uhp s).derivative.eval x=0)
  (jn:(M*(H*uhp s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 ->
   cph (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 ->
   cMG (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x)):
  s.card+2*ex+16*v+2*off<=512+h/\2*s.card+2*ex+16*v+2*off<=1024+h/\3*s.card+2*ex+16*v+2*off<=1536+h/\3*s.card+2*ex+16*v+3*off<=6825+h:=by
 let clean:=s.filter fun x=>H.rootMultiplicity x=0
 let B:=H*uhp s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (ulM s)
 have bd:B.natDegree<=s.card+h:=by
  unfold B
  rw[natDegree_mul hn (ulM _),urI]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[<-md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree<=s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=l7W M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,cph (a.rootMultiplicity x) (J.rootMultiplicity x) /\
    B.derivative.eval x≠0:=by
  intro x hx
  obtain⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine⟨one x hs hx,drJ B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,uqa,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off<=2*clean.card+h at two
 by_cases db:B.derivative≠0
 swap
 ·have dz:B.derivative=0:=of_not_not db
  have cz:clean.card=0:=by
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro x hx
   exact(good x hx).2 (by rw[dz,eval_zero])
  have gold:=avK (by
   change Ny 2 J B.derivative=0
   rw[dz]
   simp [Ny])
  change 3*s.card+2*ex+16*v+4*off<=3*clean.card+h at gold
  omega
 have jl:M.natDegree+B.derivative.natDegree=J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F)(hx:x∈triples):16<=B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact(hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F)(hx:x∈outside):4<=B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact(hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8/\Ny (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain⟨hi,nz⟩:k<8/\Ny (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ)(lt:i<k):Ny (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have jS:=ibR a M J B H W μ s₀ s triples hn bn jn db nn eq (dqQ _) rfl
    aRY four hit3 (fun y hy=>domain y (Finset.mem_union_right _ hy)) (alW db) (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   let U:=a.roots.toFinset∪M.roots.toFinset∪J.roots.toFinset
   have u:a.roots.toFinset⊆U:=Finset.subset_union_left.trans Finset.subset_union_left
   have i:M.roots.toFinset⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
   have w:=Finset.sum_congr (s₁:=U) rfl (fun x _=>aRY x)
   have l:=Finset.sum_le_sum (s:=U) (fun x _=>alW db x)
   simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ubQ.ujo a U u,ubQ.ujo M U i] at w l
   rw[show (M*(H*uhp s)).derivative=J from rfl,ubQ.ujo J U Finset.subset_union_right] at w
   have c₂:=ubQ.uj9 W U
   have c₃:=ubQ.uj9 H U
   have sm (T:Finset F)(n:ℕ):(∑ x∈U,if x∈T then n else 0)<=n*T.card:=by
    rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right)
   have c₀:=sm s₀ 1
   have c₁:=sm s 1
   have s₀':=sm s₀ 12
   have s':=sm s 8
   rcases room with r|r|⟨r,t⟩
   ·clear*-r jS jl d dep hd cnt;omega
   ·clear*-r jS jl d dep hd cnt w l deg cash c₀ c₁ c₂ c₃ s₀' s';omega
   by_cases aa:M.natDegree+17*B.derivative.natDegree≤17*(s.card+h)
   ·clear*-r jS jl d dep hd cnt deg aa
    omega
   let JJ81:=B^16*Ny 16 J B.derivative+B.derivative^17*J
   have lt:(B^16*Ny 16 J B.derivative).natDegree<(B.derivative^17*J).natDegree:=by
    rw[natDegree_mul (pow_ne_zero _ db) jn,natDegree_pow]
    apply lt_of_le_of_lt natDegree_mul_le
    rw[natDegree_pow]
    have b:=cap 16
    change _<(17*B.derivative.natDegree+J.natDegree)
    clear*-jl bd b aa
    omega
   have zdeg:JJ81.natDegree=17*B.derivative.natDegree+J.natDegree:=by
    unfold JJ81
    rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_mul (pow_ne_zero _ db) jn,natDegree_pow]
   have zn:JJ81≠0:=by intro e;rw[e,natDegree_zero] at zdeg;clear*-jl deg zdeg;omega
   have hit (x:F)(hx:x∈clean):32≤JJ81.rootMultiplicity x:=by
    have cl:=(good x hx).1
    obtain⟨m,o⟩:=Finset.mem_filter.mp hx
    rw[ones x m o] at cl
    obtain⟨_,q,_,g,f,_⟩:=cl
    have jj:16≤J.rootMultiplicity x:=by clear*-g f;omega
    apply (le_rootMultiplicity_iff zn).mpr
    exact jet32 x B J ((rootMultiplicity_pos bn).mp (by rw[rootMultiplicity_mul bn,uqa,ite_eq_left m];omega))
     ((le_rootMultiplicity_iff jn).mp jj)
   have u32:=(Finset.sum_le_sum hit).trans (ubQ.uj9 JJ81 clean)
   rw[Finset.sum_const,smul_eq_mul,zdeg] at u32
   clear*-t cnt w l deg cash c₀ c₁ c₂ c₃ s₀' s' two u32 hd jl
   omega
  have pay (y:F)(hy:y∈clean):64<=(Ny (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=ekR y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=m98 _ k (by omega) hi dv cl
   have r:=l7V y J B.derivative _ nz
   clear*-c r;omega
  obtain⟨g,u,vv,gn,un,vn,XA,hj,hd'⟩:=iHa J B.derivative jn db k van
  have hfac:Ny (2^k) J B.derivative=g^2*(vv*u.derivative+u*vv.derivative)^(2^k):=by
   rw[Ny,hj,hd',mul_comm g (u^_),mul_comm g (vv^_),u2a u g k _ le_rfl,
    u2a vv g k _ le_rfl,ite_eq_left rfl,ite_eq_left rfl,add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   linear_combination u^(2^k)*vv^(2^k)*g*(hasseDeriv (2^k) g)*CharTwo.two_eq_zero (R:=F[X])
  let Wp:=(vv*u.derivative+u*vv.derivative)^(2^k)
  have wn:Wp≠0:=by intro z;apply nz;dsimp only[Wp] at z;rw[hfac,z,mul_zero]
  have wpay (y:F)(hy:y∈clean):64<=Wp.rootMultiplicity y:=by
   have r:=pay y hy
   have ge:g.eval y≠0:=by intro z;apply(good y hy).2;rw[hd',eval_mul,z,zero_mul]
   have g0:(g^2).rootMultiplicity y=0:=by
    by_contra h0
    have ev:(g^2).eval y=0:=(rootMultiplicity_pos (pow_ne_zero 2 gn)).mp (Nat.pos_of_ne_zero h0)
    rw[eval_pow] at ev;exact ge (eq_zero_of_pow_eq_zero ev)
   rw[hfac,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 gn) wn),g0,zero_add] at r
   exact r
  have wmass:64*clean.card<=Wp.natDegree:=by
   have h1:=(Finset.sum_le_sum wpay).trans (ubQ.uj9 Wp clean)
   rwa[Finset.sum_const,smul_eq_mul,mul_comm] at h1
  have hdeg:2*g.natDegree+Wp.natDegree<=2*(s.card+h):=by
   have d1:=cap (2^k)
   rw[hfac,natDegree_mul (pow_ne_zero 2 gn) wn,natDegree_pow] at d1
   omega
  have gd:g.derivative=0:=by
   have bd2:B.derivative.derivative=0:=dqQ B
   have vp:(vv^(2^k)).derivative=0:=by
    have hk1:2^k=2^(k-1)*2:=by
     have e:k=(k-1)+1:=by omega
     conv_lhs=>rw[e,pow_succ]
    rw[hk1,pow_mul,derivative_pow]
    simp[CharTwo.two_eq_zero]
   rw[hd',derivative_mul,vp,mul_zero,add_zero] at bd2
   exact(mul_eq_zero.mp bd2).resolve_right (pow_ne_zero _ vn)
  have f9o (y:F):g.rootMultiplicity y%2=0:=by
   by_contra ne
   exact(hC4 g y gn (by omega)).1 gd
  have deep (y:F)(m:ℕ)(hy:m+1<=B.rootMultiplicity y):m<=g.rootMultiplicity y:=by
   have bxC:m<=B.derivative.rootMultiplicity y:=by
    have d':=u6n B y db;omega
   have lowJ:m<=J.rootMultiplicity y:=by
    rw[le_rootMultiplicity_iff jn];change (X-C y)^m∣J;rw[eq]
    exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff db).mp bxC) _)
     (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
   by_contra ng
   have e0:vv.eval y=0:=by
    by_contra nzv
    have ed:(vv^(2^k)).rootMultiplicity y=0:=by
     by_contra! h0
     have r:=(rootMultiplicity_pos (pow_ne_zero _ vn)).mp (Nat.pos_of_ne_zero h0)
     exact pow_ne_zero _ nzv (by simpa only [eval_pow] using (show (vv^(2^k)).eval y=0 from r))
    rw[hd',rootMultiplicity_mul (show g*vv^(2^k)≠0 by rwa[<-hd']),ed] at bxC
    omega
   have j0:u.eval y=0:=by
    by_contra nzu
    have ed:(u^(2^k)).rootMultiplicity y=0:=by
     by_contra! h0
     have r:=(rootMultiplicity_pos (pow_ne_zero _ un)).mp (Nat.pos_of_ne_zero h0)
     exact pow_ne_zero _ nzu (by simpa only [eval_pow] using (show (u^(2^k)).eval y=0 from r))
    rw[hj,rootMultiplicity_mul (show g*u^(2^k)≠0 by rwa[<-hj]),ed] at lowJ
    omega
   obtain⟨aa,bb,ww⟩:=XA
   have t:=congrArg (eval y) ww
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
   exact zero_ne_one t
  have lost2 (y:F)(hy:y∈exc):2<=g.rootMultiplicity y:=by
   obtain⟨bz,dz⟩:=first y (Finset.mem_union_right _ hy) (Finset.disjoint_left.mp disExcR hy)
   have jz:J.eval y=0:=by rw[eq,eval_add,eval_mul,eval_mul,dz,bz,mul_zero,mul_zero,add_zero]
   have gpos:0<g.rootMultiplicity y:=by
    apply(rootMultiplicity_pos gn).mpr
    by_contra ng
    change g.eval y≠0 at ng
    rw[hj,eval_mul,eval_pow] at jz
    rw[hd',eval_mul,eval_pow] at dz
    have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jz).resolve_left ng)
    have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dz).resolve_left ng)
    obtain⟨aa,bb,ww⟩:=XA
    have t:=congrArg (eval y) ww
    simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
    exact zero_ne_one t
   have:=f9o y;omega
  have dirty4 (y:F)(hy:y∈s \ clean):4<=g.rootMultiplicity y:=by
   obtain⟨hs,hnc⟩:=Finset.mem_sdiff.mp hy
   have hnr:y∉R:=by
    intro hr
    apply hnc
    refine Finset.mem_filter.mpr ⟨hs,?_⟩
    by_contra h0
    have hm:2<=B.rootMultiplicity y:=by
     unfold B;rw[rootMultiplicity_mul bn,uqa,ite_eq_left hs];omega
    have d':=u6n B y db
    exact(hit y hr).2.2 ((rootMultiplicity_pos db).mp (by omega))
   have r:=deep y 3 (dirty (van 1 (by omega)) y hs hnr)
   have:=f9o y;omega
  have highloss (y:F)(hy:y∈triples):16<=g.rootMultiplicity y:=by
   have r:=deep y 15 (pay3 y hy);have:=f9o y;omega
  have awayloss (y:F)(hy:y∈outside):4<=g.rootMultiplicity y:=by
   have r:=deep y 3 (pay4 y hy);have:=f9o y;omega
  have d1:Disjoint (s \ clean) exc:=Finset.disjoint_of_subset_left Finset.sdiff_subset sepExc
  have d2:Disjoint ((s \ clean)∪exc) triples:=
   Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset dis,sepTriple⟩
  have d3:Disjoint (((s \ clean)∪exc)∪triples) outside:=
   Finset.disjoint_of_subset_left (Finset.union_subset_union_left (Finset.union_subset_union_left Finset.sdiff_subset)) away
  have gmass:4*(s \ clean).card+2*exc.card+16*triples.card+4*outside.card<=g.natDegree:=by
   have hsum:=ubQ.uj9 g ((((s \ clean)∪exc)∪triples)∪outside)
   rw[Finset.sum_union d3,Finset.sum_union d2,Finset.sum_union d1] at hsum
   have s1:4*(s \ clean).card<=∑ y∈s \ clean,g.rootMultiplicity y:=by
    simpa[Finset.sum_const,smul_eq_mul,mul_comm] using Finset.sum_le_sum dirty4
   have s2:2*exc.card<=∑ y∈exc,g.rootMultiplicity y:=by
    simpa[Finset.sum_const,smul_eq_mul,mul_comm] using Finset.sum_le_sum lost2
   have s3:16*triples.card<=∑ y∈triples,g.rootMultiplicity y:=by
    simpa[Finset.sum_const,smul_eq_mul,mul_comm] using Finset.sum_le_sum highloss
   have s4:4*outside.card<=∑ y∈outside,g.rootMultiplicity y:=by
    simpa[Finset.sum_const,smul_eq_mul,mul_comm] using Finset.sum_le_sum awayloss
   omega
  have hcs:clean⊆s:=Finset.filter_subset _ _
  have hsc:(s \ clean).card+clean.card=s.card:=Finset.card_sdiff_add_card_eq_card hcs
  clear*-wmass hdeg gmass hsc eCount cnt count
  omega
 push Not at some
 have disAll:Disjoint (s∪exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=lOT MS η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (dqQ B) eq some hit (dirty (some 1 (by decide))) support domain first
 rcases paid with none|paid
 ·have cz:clean.card=0:=by
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro x hx
   have nx:x∈R:=by
    by_contra hh
    exact(good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
   exact(Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none
  have gold:=avK (some 1 (by decide))
  change 3*s.card+2*ex+16*v+4*off<=3*clean.card+h at gold
  omega
 have subClean:clean⊆R:=by
  intro x hx
  by_contra hh
  exact(good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
 have cardClean:clean.card<=R.card:=Finset.card_le_card subClean
 have gold:=avK (some 1 (by decide))
 change 3*s.card+2*ex+16*v+4*off<=3*clean.card+h at gold
 rw [count,eCount,cnt] at paid
 exact ⟨paid.1,paid.2.1,paid.2.2.1,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ujy
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem icn{D:kA}(S:pX D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(hn:H≠0)(eq:uog D=uof D*H)
  (h:ℕ)(upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (small:D.n1+h<=424000)(room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3)(hit:∀ x∈ufV D 3,16<=H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0):
  ∀ x:L,((D.gj 2).map ι).rootMultiplicity x<=H.rootMultiplicity x+
    (if x∈ufV D 0 then 1 else 0)+(if x∈ufV D 1 then 1 else 0):=by
 have loc:=umy.hV3 (D:=D) S mid R T normal hn eq h upper small room triples hit bd
 intro x
 have hh:((D.gj 2).map ι).rootMultiplicity x<=
     (uhp (ufV D 0)).rootMultiplicity x+(H*uhp (ufV D 1)).rootMultiplicity x:=by
  by_cases hx:∃ i:I,ufu i=x
  ·obtain⟨i,rfl⟩:=hx
   have hmap_ne:∀ p:K[X],p≠0->p.map ι≠0 :=
    fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
   have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
   have hm0:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
   have hL:(X-C (ufu i))^(2*D.k i)∣((D.ahV (D.y i) 0).comp (X^2)).map ι:=by
    rw[hnode]
    simpa only [Fin.val_zero,Nat.sub_zero] using
     u8D (D.upQ i 0).1
   have hC_dvd:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
    have hrec:=u2U D mid i
    have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
     rw[<- map_pow];ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw[hnode]
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0 :=
    hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
   have hCge:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i) :=
    (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
   by_cases hh:D.k i=0
   ·refine loc (ufu i) (D.y i) 0 0 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,hh]
     exact Or.inr (Or.inl (by decide))
    ·omega
    ·rw[pow_zero];exact one_dvd _
   by_cases ht:D.k i=1
   ·refine loc (ufu i) (D.y i) 1 2 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,ht]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    ·omega
    ·exact(pow_dvd_pow _ (by omega)).trans hL
   refine loc (ufu i) (D.y i) 3 4 ?_ ?_ ?_
   ·rw[hm0,uxS,uxS,ite_eq_right hh,ite_eq_right ht]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   ·omega
   ·exact(pow_dvd_pow _ (by omega)).trans hL
  push Not at hx
  have nz (k:ℕ):x∉ufV D k:=by
   intro h
   obtain⟨i,_,he⟩:=Finset.mem_map.mp h
   exact hx i he
  refine loc x 0 0 0 ?_ ?_ ?_
  ·rw[u5P x hx,uqa,uqa,ite_eq_right (nz 0),ite_eq_right (nz 1)]
   exact Or.inl (by decide)
  ·omega
  ·rw[pow_zero];exact one_dvd _
 rw [uqa,rootMultiplicity_mul (mul_ne_zero hn (ulM _)),uqa] at hh
 omega
end ProximityPrize.SubmissionBinaryLower.umy
namespace ProximityPrize.SubmissionBinaryLower.ujy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw NQ
open lY lY.kA lY.pX
open Hv Fl ueD ujV
open ubQ
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open umy
private theorem hIy{F:Type*} [Field F] [CharP F 2](p:F[X])(x:F)(pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0/\p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=>gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=>Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=>arg 2;arg 1;rw[<-mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem k3F{D:kA}(S:pX D)
  (mid:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(hn:H≠0)(eq:uog D=uof D*H)
  (i:I)(hk:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0->p.map ι≠0:=
  fun p hp=>(Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain⟨hmod,hm_ge,h1,aXr⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[<- map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1<=((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have hz:=mul_ne_zero aPg hb
 have q:(jF.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,uxS,hk,small]
  decide
 have j:=(hIy _ (ufu i) hz (by rw[q])).2
 rw[q] at j
 change (aJC D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S mid eq).2 (ufu i)
 simp only[utL,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,bgO] at g
 omega
private theorem l7b{F:Type*} [Field F] [CharP F 2]{J D:F[X]}{x:F}
  (jn:J≠0)(dn:D≠0)(four:4∣J.rootMultiplicity x)(hz:Ny 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply(rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[<-pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold Ny at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),<-mul_add] at hz
 have z:Ny 2 D U=0:=by
  unfold Ny
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem k3E{D:kA}(S:pX D)
  (mid:D.gj 1=0)(R T:E)
  (normal:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  {H:L[X]}(hn:H≠0)(eq:uog D=uof D*H)
  (hz:Ny 2 (aJC D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I)(hk:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have pm:(jF.map ι).rootMultiplicity (ufu i)=1:=uup i
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have ord:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hb,h,uxS,hk]
  decide
 obtain⟨dn,t⟩:=hIy _ (ufu i) hb (by rw[ord])
 obtain⟨jn,g⟩:=uzj S mid eq
 have u:=g (ufu i)
 have c:=(u1L S mid R T normal (D.y i) (ufu i)).1
 simp only[utL,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,bgO] at u c
 exact l7b (x:=ufu i) jn dn (by omega) hz (by omega)
theorem fAr(MS:ec4 L){D:kA}(S:pX D)
  (mid:D.gj 1=0)(cap: ∀ i,D.k i<=3)
  (R T:E)
  (normal:(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (outside:Finset L)(common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) /\
   ((D.gj 2).map ι).eval x=0/\((D.gj 0).map ι).eval x=0)
  (h:ℕ)(upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1<=h+2097176)
  (low:D.n1+h<=424000)
  (room:160*D.n0+350*D.n1+110*h<41943040+1320*D.n3 ∨
    1580*D.n0+3025*D.n1+985*h<367001800+10560*D.n3 ∨
    (2720*D.n0+5950*D.n1+1870*h<723517440+22440*D.n3 ∧
    1080*D.n0+698*D.n1+650*h<96469712+2048*D.n3+256*Ef.HV D+512*outside.card))
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  D.n1+2*Ef.HV D+16*D.n3+2*outside.card<=512+h/\2*D.n1+2*Ef.HV D+16*D.n3+2*outside.card<=1024+h/\3*D.n1+2*Ef.HV D+16*D.n3+2*outside.card<=1536+h/\3*D.n1+2*Ef.HV D+16*D.n3+3*outside.card<=6825+h:=by
 obtain⟨H,hn,eq⟩:=hUE (D:=D) S mid cap R T normal
 have deg:H.natDegree<=h:=by
  have d:=u5z D hn eq
  omega
 obtain⟨Di,pay4⟩:=mf7 S mid R T normal hn eq outside common
 have jn:=(uzj S mid eq).1
 obtain⟨md,nn,_⟩:=Hv.ue4
 have nn':ι (jF.coeff 1)≠0:=fun z=>nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(jF.map ι).derivative=C (ι (jF.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*uhp (ufV D 1)
 have bn:B≠0:=mul_ne_zero hn (ulM _)
 have hit: ∀ x∈ehU D H,
   (jF.map ι).eval x=0/\B.eval x=0/\B.derivative.eval x≠0:=by
  intro x hx
  obtain⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine⟨?_,h⟩
  exact(rootMultiplicity_pos aPg).mp (by change 0<(jF.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[uup i];decide)
 have doubled:=hIl S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card Di
 have triples:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold kA.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L)(hx:x∈ufV D 3):16<=H.rootMultiplicity x:=by
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(cMF S mid cap R T normal i).1
  have hh:=cME D hn eq i
  simp[u1M,h3] at hl hh
  omega
 let exc:=(Finset.univ.filter fun i:I=>D.k i=2 /\
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
 have count:exc.card=Ef.HV D:=Finset.card_map _
 have hx (x:L)(hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x /\
   0<H.rootMultiplicity x:=by
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply(rootMultiplicity_pos (biA D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,fw0 D mid i mem.2,map_zero]
  ·have hl:=(cMF S mid cap R T normal i).1
   have hh:=cME D hn eq i
   have hb:1<=u1M D i:=by rw[u1M,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (ufV D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(utL D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card<=
   2*((ufV D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(utL D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈ufV D 1∪exc,x∉ehU D H->B.eval x=0/\B.derivative.eval x=0:=by
  intro x hy aMR
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply(rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,uqa]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1];omega
   ·exact(hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine⟨xr,?_⟩
  by_contra n
  exact aMR (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:Ny 2 (aJC D H) B.derivative=0)(x:L)
   (hx:x∈ufV D 1)(aMR:x∉ehU D H):4<=B.rootMultiplicity x:=by
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=k3F S mid cap R T normal hn eq i hk
  have no2:=k3E S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((utL D 1 i).mpr hk)) aMR).2
  have small:B.rootMultiplicity (ufu i)≠1:=fun h=>drJ B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,uxS,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=mmC S mid R T normal hn eq h upper low space triples ht
 have payExc:2*Ef.HV D<=∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L)(hh:x∈exc):2<=H.rootMultiplicity x:=by
   obtain⟨a,b⟩:=hx x hh
   obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
   have ki:=(Finset.mem_filter.mp hi).2.1
   by_contra! small
   have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
   exact(Nat.ne_of_gt a) z
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L)(h1:x∈ufV D 1)(hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(hUF S mid cap R T normal hn eq x h1 hz).1
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L)(h0:x∉ufV D 0)(h1:x∉ufV D 1)
   (hh:H.rootMultiplicity x=1)(hj:0<(aJC D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,uqa,ite_eq_right h1,add_zero,hh]
  have z:(aJC D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (jF.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (drJ B x bn o)
  have pos:=(rootMultiplicity_pos aPg).mpr nz
  obtain⟨i,rfl⟩:∃i,ufu i=x:=by
   by_contra! none
   have m:=u5P x none
   exact(Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((utL D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((utL D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((utL D 3 i).mpr v)
   clear*-c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear*-k0 k1 k3 u;omega
  exact(top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((ufV D 1∪exc)∪ufV D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact u5y none D 1 mem
   obtain⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact u5y none D 3 mem
 have domain:∀ x∈(ufV D 1∪exc)∪ufV D 3,(jF.map ι).eval x=0:=by
  intro x hx
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hx with h|h
   ·rcases Finset.mem_union.mp h with h|h
    ·obtain⟨i,_,rfl⟩:=Finset.mem_map.mp h
     exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain⟨i,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   obtain⟨i,_,rfl⟩:=Finset.mem_map.mp h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  apply(rootMultiplicity_pos aPg).mp
  change 0<(jF.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))
  rw[uup]
  decide
 have bd:=iee MS (jF.map ι) ((D.gj 2).map ι) H (bgO D) (ι (jF.coeff 1))
  (ufV D 0) (ufV D 1) h aPg hn nn' hUH md' deg
  (umy.icn S mid R T normal hn eq h upper low space triples ht)
  _ (ehU D H) (Ef.HV D) D.n3 outside.card dirty eh6 boz
  (by rw[utz];exact low) (by rw[u3S,utz,boz];clear*-room;omega)
  (by
   rw[u3S,utz]
   have cw:=(hE7 D).1
   simp only[zero_pow (by decide : (4:ℕ)≠0),Polynomial.C_0,mul_zero,add_zero] at cw
   have w:(bgO D).natDegree<=((D.gj 2).map ι).natDegree+((D.gj 0).map ι).natDegree:=by
    unfold bgO
    rw[<-derivative_map,Polynomial.map_mul]
    exact(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
   clear*-cw w upper
   omega)
  exc count (by rw[utz];clear*-payExc weighted;omega) (by
   intro hz
   rw[utz]
   have r:=(hIl S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card Di).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear*-payExc r;omega)
  (ufV D 3) triples sep ht outside rfl away pay4 (uzj S mid eq).2 (by
   intro x
   have g:=(uzj S mid eq).2 x
   have c:=(u1L S mid R T normal 0 x).1
   simp only[bgO,aJC] at g
   clear*-g c
   split_ifs at g<;>omega) ones slim
  hit sepExc sepTriple (Finset.disjoint_left.mpr fun x hxe hxr=>by
   have h2:2<=B.rootMultiplicity x:=by
    unfold B;rw[rootMultiplicity_mul bn,uqa]
    obtain⟨a,_⟩:=hx x hxe;obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hxe
    have ki:=(Finset.mem_filter.mp hi).2.1
    have hp:2<=H.rootMultiplicity (ufu i):=by
     by_contra! sm;exact(Nat.ne_of_gt a) ((top i (.inr ⟨ki,by omega⟩)).2 ki)
    omega
   by_cases db0:B.derivative=0
   ·exact(hit x hxr).2.2 (by rw[db0,eval_zero])
   ·have h1:=u6n B x db0
    exact(hit x hxr).2.2 ((rootMultiplicity_pos db0).mp (by omega)))
   (l6e S mid R T normal hn eq h upper low space triples ht) domain first jn (hUF S mid cap R T normal hn eq) (mfk S mid R T normal hn eq)
 simp only[utz] at bd
 exact bd
end ProximityPrize.SubmissionBinaryLower.ujy
end Z45StrongRoomGeometry
section UnitGroupOfShallow45
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY jF)
open ubi ubw ucZ ucK
open udD (G_val)
open lY ubQ sY ujF
open LG BE
open udj (three regular)
open ucg (count ueQ)
open Ef (tM)
open Fl (ji Ec)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
private theorem dty{e v:ℕ}(h:e+3*v<=299639):e+3*v<=299640/\v<=99880:=by omega
theorem maX(MS:ujy.ec2 (AlgebraicClosure K))(hq:q=1\/q=2)(window:Xo f)
  (geom:aUK f)(derivativeGate:ujF.aJI f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hz:z∈S)(d:Hz f z (P z) (Az z))(low:ami d)
  (s:pX d.D)(mid:d.D.gj 1=0)(clean:bl6 f z)
  (R T:E)(normal:(d.D.f1.map ji).eval (Ec s)/ji (d.D.gj 2) =
    (ji jF)^3*R^4+(ji jF)^4*T^4)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  PC u₀ u₁ q S P Az (uhT q):=by
 by_cases large:1000000<S.card
 ·have ev:=uqZ window
  have agreement (t:K)(ht:t∈S):ueX.GJ<=(Az t).card:=by
   obtain⟨u⟩:=native t ht
   rw[<-u.fitSet]
   exact u.D.hAz_card
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have afE:=ueQ d cap
  have nn0:=afE.1
  have nn1:=afE.2.1
  have nn3:d.D.n3=(three f).card:=afE.2.2.2
  have nw:=d.weight
  have wl:=window.lower
  have ne:=Ef.uss d
  have basic:=uqc.mgh s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear*-hw basic
   omega
  by_cases spaceBig:8388608+160*(d.D.n3:ℤ)<=12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  ·obtain⟨Q,F,qn,qd,exc,seed,wt,van,arE⟩:=
    flu.bWv hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (dty ev).1 (dty ev).2 geom S P Az native agreement gap hz d low s mid clean
     R T normal spaceBig den red btO large
   have ticket:adN u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
    adN.lineOrder Q 2452 15472 (404404296*q) 16826660791 463916079
     (flu.u7Y q)
     (flu.cpQ q hq) qn qd seed wt
     (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=>arE z (Finset.mem_sdiff.mp hz).1)
   refine⟨F,1,fun _=>S \ F,fun _=>5929000000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
   ·intro v hv
    by_cases he:v∈F
    ·exact Finset.mem_union_left _ he
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
   ·rw[Fin.sum_univ_one]
    unfold uhT acI acH
    omega
  ·by_cases band:20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)
   ·have wld:5242874<=d.D.W_F:=by rw[d.weight];exact wl
    have geoSpace:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
     clear*-spaceBig co wld
     omega
    have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1<=h+2097176:=by
     clear*-co wld
     omega
    have geo (outside:Finset (AlgebraicClosure K))
        (common:∀ x∈outside,(∀ i:I,Hv.ι (BinaryIRSProfile.domain i)≠x) /\
          ((d.D.gj 2).map Hv.ι).eval x=0/\((d.D.gj 0).map Hv.ι).eval x=0):
        b1l.Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3
          (Ef.HV d.D) outside.card:=by
     unfold b1l.Geo
     dsimp only
     rw[<- co]
     refine⟨by omega,?_⟩
     by_cases small:d.D.n1+h<=424000
     ·by_cases room:160*d.D.n0+350*d.D.n1+110*h<41943040+1320*d.D.n3 ∨
       1580*d.D.n0+3025*d.D.n1+985*h<367001800+10560*d.D.n3 ∨
       (2720*d.D.n0+5950*d.D.n1+1870*h<723517440+22440*d.D.n3 ∧
        1080*d.D.n0+698*d.D.n1+650*h<96469712+2048*d.D.n3+256*Ef.HV d.D+512*outside.card)
      ·have receipt:=ujy.fAr (ujy.hV8 MS) s mid low.orderCap R T normal
        outside common h upper small room geoSpace
       exact Or.inr (Or.inr (Or.inl (by have first:=receipt.2.2.1; omega)))
      ·exact Or.inr (Or.inl (by clear*-room;omega))
     ·exact Or.inl (by omega)
    have finish (F:Finset K)(exc:F.card<=2097152*(42*q)+10000000000000000*q)(ticket:adN u₀ u₁ q (S \ F) P Az (5929000000000000000*q)):
        PC u₀ u₁ q S P Az (uhT q):=by
     refine⟨F,1,fun _=>S \ F,fun _=>5929000000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
     ·intro v hv
      by_cases he:v∈F
      ·exact Finset.mem_union_left _ he
      ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
     ·rw[Fin.sum_univ_one]
      unfold uhT acI acH
      omega
    by_cases few:d.D.n1<=50000
    ·obtain⟨Q,F,qn,qd,exc,seed,wt,van,arE⟩:=
      dDQ.bWv hq f window.lower
       (le_trans window.weightCap (by decide)) window.height
       plane derivativeGate (dty ev).1 (dty ev).2 geom S P Az native agreement gap hz d low s mid clean
       R T normal band den red btO large few geo
     exact finish F exc (adN.lineOrder Q 2942 18538 (504026056*q) 20068154533 372103145
      (dDQ.u7Y q) (dDQ.cpQ q hq) qn qd seed wt
      (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=>arE z (Finset.mem_sdiff.mp hz).1))
    ·by_cases many:95000<=d.D.n1
     ·obtain⟨Q,F,qn,qd,exc,seed,wt,van,arE⟩:=
       esT.bWv hq f window.lower
        (le_trans window.weightCap (by decide)) window.height
        plane derivativeGate (dty ev).1 (dty ev).2 geom S P Az native agreement gap hz d low s mid clean
        R T normal band den red btO large many geo
      exact finish F exc (adN.lineOrder Q 5181 23754 (592632680*q) 25066628696 316372247
       (esT.u7Y q) (esT.cpQ q hq) qn qd seed wt
       (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
       (fun z hz=>arE z (Finset.mem_sdiff.mp hz).1))
     ·obtain⟨Q,F,qn,qd,exc,seed,wt,van,arE⟩:=
       b1l.bWv hq f window.lower
        (le_trans window.weightCap (by decide)) window.height
        plane derivativeGate (dty ev).1 (dty ev).2 geom S P Az native agreement gap hz d low s mid clean
        R T normal band den red btO large (by omega) geo
      exact finish F exc (adN.lineOrder Q 3028 15778 (574923390*q) 17054090145 326155145
       (b1l.u7Y q) (b1l.cpQ q hq) qn qd seed wt
       (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
       (fun z hz=>arE z (Finset.mem_sdiff.mp hz).1))
   ·have wld:5242874<=d.D.W_F:=by rw[d.weight];exact wl
    have room:110*d.D.n0+175*d.D.n1+85*h<20971520+690*d.D.n3:=by
     clear*-band co wld;omega
    have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
     clear*-spaceBig co wld;omega
    have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1<=h+2097176:=by
     clear*-co wld
     omega
    have lowerN:d.D.n1+h<=424000:=by
     have vcut:16*d.D.n3<=h:=by unfold h;omega
     clear*-room space vcut co wld
     omega
    let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
     ∀ x∈outside,(∀ i:I,Hv.ι (BinaryIRSProfile.domain i)≠x) /\
      ((d.D.gj 2).map Hv.ι).eval x=0/\((d.D.gj 0).map Hv.ι).eval x=0
    have bound:d.D.W_F-5242874<=434716:=by
     have hi:f.WF<=5677590:=le_trans window.weightCap (by decide)
     rw[d.weight]
     exact Nat.sub_le_sub_right hi 5242874
    have loc:=umy.lYu s mid low.orderCap R T normal bound h upper lowerN space
    have aoM (outside:Finset (AlgebraicClosure K))(common:AtSite outside):=
     ujy.fAr (ujy.hV8 MS) s mid low.orderCap R T normal outside common h upper lowerN
      (by left; have vcut:16*d.D.n3<=h:=by unfold h;omega
          clear*-room vcut
          omega) space
    have band (outside:Finset (AlgebraicClosure K))(common:AtSite outside):
       110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)<=20971520+690*(d.D.n3:ℤ)/\12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ)/\3*((d.D.W_F:ℤ)-5242874)<=3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4/\3*(d.D.n1:ℤ)+2*((Ef.HV d.D):ℤ)+16*(d.D.n3:ℤ)+3*(outside.card:ℤ)<=6825+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176):=by
     have pay:=aoM outside common
     clear*-pay co band spaceBig wld loc
     omega
    have hloc:((d.D.gj 2).natDegree:ℤ)<=(d.D.n0:ℤ)+(d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176):=by
     have l1:=loc.1
     rw[Polynomial.natDegree_map_eq_of_injective Hv.ι.injective] at l1
     clear*-l1 co wld
     omega
    obtain⟨Q,F,qn,qd,exc,seed,wt,van,arE⟩:=
     dg1.bWv hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (dty ev).1 (dty ev).2 geom S P Az native agreement S (Finset.Subset.refl _)
      (by intro t ht;norm_num) gap
      hz d low s mid clean R T normal band hloc den red btO large
    have ticket:adN u₀ u₁ q (S \ F) P Az (5926000000000000000*q):=
     adN.lineOrder Q 2040 15712 (679875286*q) 16718054315 272155999
      (dg1.u7Y q)
      (by rcases hq with rfl | rfl<;>decide+kernel) qn qd seed wt
      (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=>arE z (Finset.mem_sdiff.mp hz).1)
    refine⟨F,1,fun _=>S \ F,fun _=>5926000000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT acI acH
     omega
 ·refine⟨S,0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,Finset.subset_union_left,fun i=>Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold uhT acI acH
  omega
end
section
open ubl (wY N)
open ubi ubw ucq lY
open ucZ ucK ucz umH Fa
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot ehg ehf)
open scoped Classical BigOperators
set_option maxHeartbeats 260000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
open Ew Hv VE NQ
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{z:K}{P:K[X]}{Az:Finset I}
private theorem hZf(D:kA)(x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x /\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.uqE 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
 rw[coeff_map,coeff_map,ulj,ulj,b,a]
 exact⟨rfl,rfl⟩
private theorem iah(v:K[X])(x:K)(n:v≠0)(h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact(rootMultiplicity_pos z).mp (by omega)
private theorem nqs(D:kA)(x y:K)
  (a:(D.gj 2).eval x=0)(b:(D.gj 1).eval x=0)
  (low:((tU x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (tU x y D.f1)).coeff 0=0:=by
  rw[residue,coeff_map,Polynomial.coe_evalRingHom,<-coeff_zero_eq_eval_zero,low]
 rw[urd,c,taylor_C,coeff_C_zero] at z
 rw[c,z,Polynomial.C_0]
noncomputable def aWN {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=1/\exceptional f i /\
  (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem uir{i:I}:
  i∈aWN f↔f.k i=1/\exceptional f i /\
  (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only[aWN,Finset.mem_filter,Finset.mem_univ,true_and]
theorem hNT(d:Hz f z P Az)(i:I)(two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈aWN f:=by
 let x:=BinaryIRSProfile.domain i
 obtain⟨v₂,w₂⟩:=iah _ _ d.D.GV a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact uir.mpr ⟨by rw[<-d.orders,two],
  (d.slopeFibre i).mp (nqs d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((hZf d.D x).2.trans w₂)⟩
noncomputable def PB {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\exceptional f i /\
  ((GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
   (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem ukj{i:I}:
  i∈PB f↔f.k i=2/\exceptional f i /\
  ((GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 \/
   (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only[PB,Finset.mem_filter,Finset.mem_univ,true_and]
theorem fxG(d:Hz f z P Az)(i:I)(two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈PB f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.GV).mp a
 obtain⟨v₁,w₁⟩:=iah _ _ bn b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact ukj.mpr ⟨by rw[<-d.orders,two],
  (d.slopeFibre i).mp (nqs d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((hZf d.D x).1.trans w₁))⟩
theorem fxF(d:Hz f z P Az)(i:I)(two:f.k i=2)(ex:exceptional f i)
 (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈PB f:=by
 obtain⟨_,w₂⟩:=iah _ _ d.D.GV a
 exact ukj.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((hZf d.D _).2.trans w₂))⟩
noncomputable def umK {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 PB f∪aWN f
noncomputable def utI {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 (aWN f).filter fun i=>(GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0 /\
  (GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem jmF(d:Hz f z P Az)(i:I)(two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2<=(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2<=(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈utI f:=by
 let x:=BinaryIRSProfile.domain i
 obtain⟨_,w₁⟩:=iah _ _ bn b
 exact Finset.mem_filter.mpr ⟨hNT d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((hZf d.D x).1.trans w₁)⟩
theorem eeh(f:Model u₀ u₁ q):
  ∃ S⊆umK f,S.card=min 45000 (umK f).card /\
   min 45000 (utI f).card<=(S∩utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (utI f).card)
 obtain⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 45000 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uhD {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 (eeh f).choose
theorem u2y:uhD f⊆umK f:=(eeh f).choose_spec.1
theorem u2x:(uhD f).card=min 45000 (umK f).card:=
 (eeh f).choose_spec.2.1
noncomputable def uh6 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD f∩utI f
theorem hWE:min 45000 (utI f).card<=(uh6 f).card:=
 (eeh f).choose_spec.2.2
noncomputable def uno {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD f∩aWN f
noncomputable def uiB {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uhD f∩PB f
noncomputable def ukc {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I:=
 uno f \ uh6 f
theorem mLU:uh6 f⊆uno f:=by
 intro i hi
 obtain⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem dr5:(uno f).card=(ukc f).card+(uh6 f).card:=
 (Finset.card_sdiff_add_card_eq_card mLU).symm
theorem ur5:
  uhD f=uiB f∪uno f:=by
 rw[uiB,uno,<-Finset.inter_union_distrib_left]
 exact(Finset.inter_eq_left.mpr u2y).symm
theorem drS:
  (uhD f).card=(uiB f).card+(uno f).card:=by
 rw[ur5]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open LA Sc ufW Fa
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ucb
theorem cMd{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hsh:i∈aWN f):
  ∃ L:Nu K,L≠0/\Pl L 0 (3) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Nu K)^(2*f.k i-1)*L:=by
 obtain⟨one,jR,top⟩:=uir.mp hsh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from jR,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L,deg,lc,form⟩:=ueK.bOM f i jR
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i jR)
 have max_deg:L.natDegree<=3:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (GU (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(GU (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(GU (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have alW:(GU (f.F.coeff 0) x).coeff _=(GU (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at alW
   have zx:=leadingCoeff_eq_zero.mp (alW.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height jR L form b
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ)(nz:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=3/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem cpe{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hsh:i∈utI f):
  ∃ L:Nu K,L≠0/\Pl L 0 (1) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Nu K)^(2*f.k i-1)*L:=by
 obtain⟨sh,top4,top3⟩:=Finset.mem_filter.mp hsh
 obtain⟨one,jR,top⟩:=uir.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from jR,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L,deg,lc,form⟩:=ueK.bOM f i jR
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i jR)
 have max_deg:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (GU (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(GU (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(GU (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have alW:(GU (f.F.coeff 0) x).coeff _=(GU (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at alW
   have zx:=leadingCoeff_eq_zero.mp (alW.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  have no (r:ℕ)(hr:0<r)(z:(GU (f.F.coeff 0) x).coeff r=0):
    (GU (f.F.coeff 0) x).natDegree≠r:=by
   intro eq
   rw[<-eq,coeff_natDegree] at z
   rw[leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
   omega
  have h4:=no 4 (by decide) top4
  have h3:=no 3 (by decide) top3
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height jR L form b
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ)(nz:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem nWt{R:Type*} [CommRing R](p:R[X])(x:R)(n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem nTq(p:K[X][X])(x:K[X])(de:p.natDegree<=5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[nWt _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem lMZ{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(one:f.k i=2)(jR:ueK.exceptional f i)
  (top:(GU (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:Nu K,L≠0/\Pl L 0 (1) H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Nu K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from jR,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L,deg,lc,form⟩:=ueK.bOM f i jR
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i jR)
 have max_deg:L.natDegree<=1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[<-form,natDegree_X_pow] at d
  change (taylor y (GU (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(GU (f.F.coeff 0) x).natDegree<=5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(GU (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have alW:(GU (f.F.coeff 0) x).coeff _=(GU (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at alW
   have zx:=leadingCoeff_eq_zero.mp (alW.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  ueK.u1F f i height jR L form b
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ)(nz:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uxN{u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈PB f):
  ∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 1 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Nu K)^r*L:=by
 obtain⟨two,jR,alt⟩:=ukj.mp hi
 rcases alt.symm with top|hc
 ·obtain⟨L,n,b,h⟩:=lMZ f height i two jR top
  rw[two] at h
  exact⟨3,by decide,L,n,b,h⟩
 refine⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=al1 x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:al1 x y (f.F.coeff 1)=0:=by
  change taylor y (GU (f.F.coeff 1) x)=0
  rw[show GU (f.F.coeff 1) x=0 from jR,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,<-f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain⟨L₀,deg₀,lc,form₀⟩:=ueK.bOM f i jR
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have sQ:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(nTq _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,sQ,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree<=1:=by
  rw[show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw[form₀,hdiv,<-mul_assoc,<-pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i jR)
 have hn:L≠0:=fun h=>hn₀ (by rw[hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree<=H:=
  by
   rw[show L=L₀.divX from rfl,coeff_divX]
   apply ueK.u1F f i height jR L₀
   rw[two]
   exact form₀
 refine⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ)(nz:c3 (L.map C:Nu K) a b j≠0):
    a=0/\b<=1/\j<=H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=>e (by rw[z,coeff_zero])
   exact⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.MX
end
end UnitGroupOfShallow45
section UnitBetaDirectBase6436
namespace ProximityPrize.SubmissionBinaryLower.ufn
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
abbrev GJ:ℕ:=1476421
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn.bNF
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl
open ucZ
open uld (avd co7)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open LA Sc
open ucb BE sY
open MX
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open Ef (tM)
open KW (TB)
open Sf Fa
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
theorem upI{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az):
  three f⊆Az:=by
 intro i hi
 rw[<- d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
end ProximityPrize.SubmissionBinaryLower.ufn.bNF
end UnitBetaDirectBase6436
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bde:tK:=⟨7440737,5727531,393693,1689698,107903,38338,426875⟩
theorem ivV(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ)(hh:cRr H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ+7440737:=by
 obtain⟨⟨f4,f4_1⟩,f5,⟨f6,_⟩,f7,f9,f10,_,⟨f12,f12_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,f22,f23,⟨f25,f25_1⟩,f27,f28,f37,f40,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-7440738:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain h1|h1:=lt_or_ge x2 0
  ·obtain h2|h2:=lt_or_ge x3 0
   ·linarith only[f12_1,oK,f19,f20,f25_1,h1,h2]
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·linarith only[jR,f10,f13,oK,jW,f20,f20_1,f22,f27,f4_1,f9,h2]
  ·linarith only[jR,f10,f12,f13,jW,f19,f20,f28,f5,f7,f9,h1]
 ·obtain f23|f23|f23:=f23
  ·linarith only[f20,f23]
  ·linarith only[jR,f10,f13,jW,kI,f20_1,f23,f28,f4_1,f5,f9]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[f20,f37]
   ·linarith only[f13,f20_1,f37,f6,f7]
   ·linarith only[oK,f20,f37,f7]
   ·linarith only[oK,f20,f20_1,f37,f7]
   ·linarith only[f13,f19_1,f20,f37,f6,f7]
   ·linarith only[f13,oK,f20,f20_1,f37,f6,f7]
   ·linarith only[jR,f10,oK,jW,f19_1,f20,f23,f28,f37,f4_1,f9]
   ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
    ·linarith only[f20,f40]
    ·linarith only[f13,f20_1,f40,f6,f7]
    ·linarith only[oK,f20,f40,f7]
    ·linarith only[oK,f20,f20_1,f40,f7]
    ·linarith only[f13,f19_1,f20,f40,f6,f7]
    ·linarith only[f13,oK,f20,f20_1,f40,f6,f7]
    ·linarith only[jR,f10,oK,jW,f19_1,f20,f23,f27,f37,f40,f4_1,f9]
    ·obtain h3|h3:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,f20_1,f23,f27,f37,f40,f4_1,f9,h3]
     ·linarith only[jR,f10,oK,kI,f19_1,f23,f40,f4_1,f5,f9,h3]
    ·obtain h4|h4:=lt_or_ge φ 1
     ·obtain h5|h5:=lt_or_ge x3 0
      ·linarith only[jR,f10,jW,f20_1,f23,f37,f4,f40,f5,f6,f9,h4,h5]
      ·linarith only[jR,f10,jW,f19_1,f20,f23,f27,f40,f4_1,f6,f9,h4,h5]
     ·obtain h6|h6:=lt_or_ge ρ 0
      ·linarith only[jR,f10,oK,jW,f20_1,f23,f40,f4_1,f6,f9,h4,h6]
      ·obtain h7|h7:=lt_or_ge x3 (-1)
       ·linarith only[jR,f10,oK,kI,f20_1,f23,f37,f40,f4_1,f5,f6,f9,h7]
       ·linarith only[jR,f10,f13,jW,f19_1,f25,f4_1,f5,f9,h4,h6,h7]
theorem iwJ{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=0):
 0<=437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(Ce 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+7440737:=by
 have hL:=ivV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSD s dv info lev)
 linarith only[hL]
theorem ivW(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ)(hh:cRs H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ+5727531:=by
 obtain⟨_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,_,_,f13,oK,jW,kI,_,⟨f19,f19_1⟩,f20,_,f23,_,f26,_,_,_,f33,f34,⟨f35,_⟩,_,f43,f44,_,f46,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-5727532:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·linarith only[jR,f10,f13,jW,f19,f20,f26,f34,f4_1,f9]
  ·linarith only[f20,f26_1]
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·obtain f23|f23|f23:=f23
   ·linarith only[f20,f23]
   ·linarith only[jR,f10,f13,jW,kI,f20_1,f23,f34,f4_1,f5,f9]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f20,f26,f43,f7]
    ·linarith only[f20,f20_1,f26,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f26,f43,f6,f7]
    ·linarith only[jR,f10,jW,f19_1,f20,f23,f26,f34,f43,f4_1,f9]
    ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
     ·linarith only[f20,f44]
     ·linarith only[f13,f20_1,f44,f6,f7]
     ·linarith only[f20,f26,f44,f7]
     ·linarith only[f20,f20_1,f26,f44,f7]
     ·linarith only[f13,f19_1,f20,f44,f6,f7]
     ·linarith only[f13,f20,f20_1,f26,f44,f6,f7]
     ·linarith only[jR,f10,jW,kI,f19_1,f23,f26,f33,f43,f44,f4_1,f6_1,f9]
     ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
      ·linarith only[f20,f46]
      ·linarith only[f13,f20_1,f46,f6,f7]
      ·linarith only[f20,f26,f46,f7]
      ·linarith only[f20,f20_1,f26,f46,f7]
      ·linarith only[f13,f19_1,f20,f46,f6,f7]
      ·linarith only[f13,f20,f20_1,f26,f46,f6,f7]
      ·linarith only[jR,f10,jW,f19_1,f20,f23,f26,f33,f43,f46,f4_1,f9]
      ·linarith only[jR,f10,jW,kI,f19_1,f23,f26,f46,f4_1,f5,f9]
      ·obtain h1|h1:=lt_or_ge x6 0
       ·linarith only[jR,f10,kI,f20_1,f23,f26,f44,f46,f4_1,f5,f6,f9,h1]
       ·linarith only[jR,f10,jW,f19_1,f23,f26,f33,f35,f43,f46,f4_1,f6_1,f9,h1]
  ·linarith only[jR,f10,oK,jW,kI,f20_1,f26,f34,f4_1,f5,f9]
theorem iwK{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=0):
 0<=437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(Ce 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+5727531:=by
 have hL:=ivW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSE s dv info lev)
 linarith only[hL]
theorem ivX(H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ)(hh:cRt H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0<=497944*H+3502056*a+107903*i+426875*m-1689698*x0-38338*xA+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ:=by
 obtain⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,f49,f50,_,⟨f111,_⟩,_,f104,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-497944*H-3502056*a-107903*i-426875*m+1689698*x0+38338*xA-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-1:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge t 1
   ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
    ·obtain h2|h2:=lt_or_ge x3 0
     ·linarith only[oK,f19,f20,f35_1,f7,h2]
     ·linarith only[jR,f10,f13,jW,f20,f20_1,f22,f26,f26_1,f37,f5,f9,h2]
    ·linarith only[f13,f19,f26,f6,h1]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·obtain h4|h4:=lt_or_ge ρ 0
     ·linarith only[f22,f8,g2_1,h3,h4]
     ·linarith only[jR,f10,jW,f20,f20_1,f27,f38,f5,f6_1,f7,f9,h1,h4]
    ·obtain h5|h5:=lt_or_ge t 2
     ·linarith only[jR,f10,f111,f13,jW,f19,f20,f22,f27,f38,f3_1,f9,h3,h5]
     ·obtain h6|h6:=lt_or_ge x1 2
      ·obtain h7|h7:=lt_or_ge x3 1
       ·linarith only[f19,f20,f22,f35_1,g2,h3,h7]
       ·linarith only[jR,f10,jW,f20_1,f27,f35,f37,f3_1,f6_1,f8,f9,g2_1,h5,h6,h7]
      ·linarith only[jR,f10,f13,jW,f19,f20,f22,f27,f38,f3_1,f4_1,f9,h6]
 ·obtain f21|f21|f21|f21:=f21
  ·linarith only[f20,f21]
  ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
   ·linarith only[f20,f47]
   ·linarith only[f13,f20_1,f47,f6,f7]
   ·linarith only[oK,f20,f47,f7]
   ·linarith only[oK,f20,f20_1,f47,f7]
   ·linarith only[f13,f19_1,f20,f47,f6,f7]
   ·linarith only[f13,f20,f20_1,f21,f47,f6,f7]
   ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
    ·linarith only[f20,f49]
    ·linarith only[f13,f20_1,f49,f6,f7]
    ·linarith only[oK,f20,f49,f7]
    ·linarith only[oK,f20,f47,f49,f7]
    ·linarith only[f13,f19_1,f20,f49,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
    ·obtain h8|h8:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h8]
     ·obtain h9|h9:=lt_or_ge x3 0
      ·linarith only[f35_1,f47,h9]
      ·obtain rR|rR:=lt_or_ge x1 2
       ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f47,f49,f4_1,f9,g2_1,rR,h8]
       ·obtain lW|lW:=lt_or_ge ρ (-1)
        ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f38,f4_1,f9,lW,h8]
        ·linarith only[jR,f10,oK,kI,f19_1,f21,f27,f35,f3_1,f49,f9,rR,lW,h9]
    ·obtain qG|qG:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,qG]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f9,qG]
    ·obtain DW|DW:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,DW]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f9,DW]
    ·obtain BO|BO:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,BO]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f6,f9,BO]
    ·obtain Gh|Gh:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,Gh]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f6,f9,Gh]
    ·obtain Cl|Cl:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,Cl]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f6,f9,Cl]
    ·obtain mD|mD:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,mD]
     ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f47,f49,f4_1,f6,f9,mD]
   ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
    ·linarith only[f20,f50]
    ·linarith only[f13,f20_1,f50,f6,f7]
    ·linarith only[oK,f20,f50,f7]
    ·linarith only[oK,f20,f20_1,f50,f7]
    ·linarith only[f13,f19_1,f20,f50,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f50,f6,f7]
    ·obtain lO|lO:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,lO]
     ·obtain sU|sU:=lt_or_ge x1 2
      ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f37,f47,f4_1,f50,f9,g2_1,lO,sU]
      ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f37,f3_1,f47,f4_1,f9,lO,sU]
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·linarith only[f20,f49]
     ·linarith only[f13,f20_1,f49,f6,f7]
     ·linarith only[oK,f20,f49,f7]
     ·linarith only[oK,f20,f20_1,f49,f7]
     ·linarith only[f13,f19_1,f20,f49,f6,f7]
     ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
     ·obtain tV|tV:=lt_or_ge ρ 1
      ·obtain lJ|lJ:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,lJ]
       ·obtain BT|BT:=lt_or_ge x1 1
        ·linarith only[f11,oK,g2_1,tV,lJ,BT]
        ·obtain My|My:=lt_or_ge ρ 0
         ·obtain HM|HM:=lt_or_ge H 6
          ·linarith only[jR,f10,f11,kI,f20_1,f21,f27,f37,f47,f4_1,f9,lJ,My,HM]
          ·linarith only[jR,f10,f11,oK,kI,f20_1,f27,f37,f47,f4_1,f9,lJ,HM]
         ·linarith only[jR,f10,oK,kI,f19_1,f21,f27,f3_1,f49,f4_1,f9,BT,My]
      ·obtain f104|f104|f104:=f104
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f21,f27,f49,f5,f9,tV]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f21,f27,f49,f4_1,f5,f9]
       ·linarith only[jR,f10,f104,oK,f19_1,f21,f27,f49,f4_1,f5,f9,tV]
     ·obtain GD|GD:=lt_or_ge ρ 1
      ·obtain NN|NN:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,NN]
       ·obtain h27|h27:=lt_or_ge x1 1
        ·linarith only[f11,oK,g2_1,GD,NN,h27]
        ·obtain NK|NK:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f49,f4_1,f9,NN,NK]
         ·linarith only[jR,f10,oK,kI,f19_1,f21,f27,f3_1,f49,f4_1,f9,h27,NK]
      ·obtain f104|f104|f104:=f104
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f21,f27,f49,f5,f9,GD]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f21,f27,f49,f4_1,f5,f9]
       ·linarith only[jR,f10,f104,oK,f19_1,f21,f27,f49,f4_1,f5,f9,GD]
     ·obtain EB|EB:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,EB]
      ·obtain Ki|Ki:=lt_or_ge ρ 1
       ·obtain OQ|OQ:=lt_or_ge x1 1
        ·linarith only[f11,oK,g2_1,EB,Ki,OQ]
        ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f3_1,f49,f4_1,f9,EB,OQ]
       ·linarith only[jR,f10,oK,kI,f20_1,f21,f27,f49,f4_1,f5,f9,Ki]
     ·obtain Si|Si:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,Si]
      ·linarith only[jR,f10,f11,oK,kI,f19_1,f21,f27,f49,f4_1,f5,f6,f9,Si]
     ·obtain MD|MD:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,MD]
      ·obtain h34|h34:=lt_or_ge ρ 1
       ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f49,f4_1,f6,f9,MD,h34]
       ·linarith only[jR,f10,oK,kI,f20_1,f21,f27,f49,f5,f6,f7,f9,h34]
     ·obtain h35|h35:=lt_or_ge ρ 1
      ·obtain h36|h36:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h36]
       ·obtain h37|h37:=lt_or_ge x1 1
        ·linarith only[f11,oK,g2_1,h35,h36,h37]
        ·obtain h38|h38:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f49,f4_1,f6,f9,h36,h38]
         ·linarith only[jR,f10,oK,kI,f20_1,f21,f27,f3_1,f49,f4_1,f6,f9,h37,h38]
      ·obtain f104|f104|f104:=f104
       ·linarith only[jR,f10,f104,oK,kI,f20_1,f21,f27,f49,f5,f6,f9,h35]
       ·linarith only[jR,f10,f104,oK,kI,f20_1,f21,f27,f49,f4_1,f5,f6,f9]
       ·linarith only[jR,f10,f104,oK,f20_1,f21,f27,f49,f4_1,f5,f6,f9,h35]
     ·obtain h39|h39:=lt_or_ge ρ 1
      ·obtain h40|h40:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h40]
       ·obtain h41|h41:=lt_or_ge x1 1
        ·linarith only[f11,oK,g2_1,h39,h40,h41]
        ·obtain h42|h42:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f49,f4_1,f6,f9,h40,h42]
         ·linarith only[jR,f10,oK,kI,f20_1,f21,f27,f3_1,f49,f4_1,f6,f9,h41,h42]
      ·obtain f104|f104|f104:=f104
       ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
        ·linarith only[jR,f10,oK,kI,f19_1,f21,f26,f26_1,f5,f50,f9,h39]
        ·linarith only[jR,f10,f104,kI,f19_1,f21,f26,f27,f4_1,f50,f9,h39]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f21,f27,f4_1,f5,f50,f9]
       ·linarith only[jR,f10,f104,oK,f19_1,f21,f27,f4_1,f5,f50,f9,h39]
    ·obtain h43|h43:=lt_or_ge ρ 1
     ·obtain h44|h44:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h44]
      ·obtain h45|h45:=lt_or_ge x1 1
       ·linarith only[f11,oK,g2_1,h43,h44,h45]
       ·obtain h46|h46:=lt_or_ge ρ 0
        ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f4_1,f50,f6,f9,h44,h46]
        ·linarith only[jR,f10,oK,kI,f20_1,f21,f27,f3_1,f4_1,f50,f6,f9,h45,h46]
     ·obtain f104|f104|f104:=f104
      ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain h47|h47:=lt_or_ge x3 (-1)
        ·linarith only[f104,oK,f20_1,f47,f7,h47]
        ·linarith only[jR,f10,f13,kI,f19_1,f26_1,f35,f5,f50,f6,f7,f9,h43,h47]
       ·linarith only[jR,f10,f104,kI,f20_1,f21,f26,f27,f4_1,f50,f6,f9,h43]
      ·obtain h48|h48:=lt_or_ge x2 3
       ·linarith only[f104,f11_1,h48]
       ·linarith only[jR,f10,f11,oK,kI,f20_1,f21,f27,f4_1,f5,f50,f6,f9,h48]
      ·linarith only[jR,f10,f104,oK,f20_1,f21,f27,f4_1,f5,f50,f6,f9,h43]
  ·linarith only[jR,f10,f13,jW,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
  ·linarith only[jR,f10,f13,jW,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
theorem iwL{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=0):
 0<=437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(Ce 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=ivX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSF s dv info lev)
 linarith only[hL]
theorem ivY(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ)(hh:cRu H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ-393693:=by
 obtain⟨⟨_,f4_1⟩,_,f9,f10,_,f13,oK,jW,kI,⟨f19,_⟩,_,_,_,f27,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ+393692:=by clear*-bad0;omega
 linarith only[jR,f10,f13,oK,jW,kI,f19,f27,f4_1,f9]
theorem iwM{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=0):
 0<=437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(Ce 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))-393693:=by
 have hL:=ivY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSG s dv info lev)
 linarith only[hL]
theorem ivZ(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ)(hh:cRv H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ:=by
 obtain⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,_,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,_,_,_,f104,f108,_,⟨gdv,_⟩,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-1:=by clear*-bad0;omega
 obtain f31|f31|f31:=f31
 ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
  ·obtain f30|f30|f30:=f30
   ·obtain h1|h1:=lt_or_ge ρ 0
    ·obtain h2|h2:=lt_or_ge x3 0
     ·obtain h3|h3:=lt_or_ge t 3
      ·linarith only[f19,f31,f6,f8,h1,h3]
      ·obtain h4|h4:=lt_or_ge x4 1
       ·linarith only[f19,f30,f33_1,f48,h1,h4]
       ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,h4]
     ·linarith only[f12,h1,h2]
    ·obtain h5|h5:=lt_or_ge x4 0
     ·linarith only[f19,f30,f33_1,f48,f7,h5]
     ·linarith only[jR,f10,f13,jW,f30,f31,f35,f48,f5,f9,h1,h5]
   ·linarith only[f30,f48]
   ·obtain h6|h6:=lt_or_ge x4 0
    ·linarith only[oK,f19,f33_1,f48,f7,h6]
    ·linarith only[jR,f10,f13,oK,jW,f30,f31,f35,f48,f5,f9,h6]
  ·linarith only[f13,f19,f48,f6,f7]
  ·obtain f30|f30|f30:=f30
   ·obtain h7|h7:=lt_or_ge ρ 0
    ·linarith only[f30,f48,f8,h7]
    ·obtain h8|h8:=lt_or_ge x4 0
     ·linarith only[f19,f30,f33_1,f48,f7,h8]
     ·obtain h9|h9:=lt_or_ge x0 1
      ·linarith only[jR,f10,f13,jW,f19,f30,f31,f33,f35,f9,h8,h9]
      ·linarith only[jR,f10,f13,jW,f19,f36,f48,f5,f9,h7,h9]
   ·linarith only[oK,f30,f48,f7]
   ·obtain rR|rR:=lt_or_ge x4 0
    ·linarith only[oK,f19,f33_1,f48,f7,rR]
    ·linarith only[jR,f10,oK,jW,f19,f30,f31,f33,f35,f5,f9,rR]
  ·linarith only[oK,f19,f48,f7,f8]
  ·linarith only[f13,f19_1,f48,f6,f7,f8]
  ·linarith only[f13,oK,f19,f48,f6,f7,f8]
  ·obtain f30|f30|f30:=f30
   ·obtain lW|lW:=lt_or_ge x4 0
    ·linarith only[f33_1,f48,lW]
    ·obtain qG|qG:=lt_or_ge τ 1
     ·obtain DW|DW:=lt_or_ge ρ 0
      ·obtain BO|BO:=lt_or_ge x3 0
       ·obtain Gh|Gh:=lt_or_ge t 3
        ·linarith only[f19,f31,f6,f8,DW,Gh]
        ·obtain Cl|Cl:=lt_or_ge x4 1
         ·linarith only[f19,f30,f33_1,qG,DW,Cl]
         ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,Cl]
       ·linarith only[f12,DW,BO]
      ·linarith only[jR,f10,f13,jW,f30,f31,f35,f5,f9,lW,qG,DW]
     ·obtain mD|mD:=lt_or_ge x2 1
      ·linarith only[f11_1,qG,mD]
      ·obtain lO|lO:=lt_or_ge x3 0
       ·obtain sU|sU:=lt_or_ge a 6
        ·obtain f20|f20:=f20
         ·linarith only[f20,qG]
         ·linarith only[jR,f10,f11,jW,f20,f31,f33,f35,f4_1,f9,lW,mD,sU]
        ·linarith only[jR,f10,f11,kI,f19,f30,f31,f35,f4_1,f9,lW,mD,sU]
       ·linarith only[jR,f10,f11,f12,kI,f19_1,f31,f35,f48,f4_1,f9,lW,mD,lO]
   ·obtain tV|tV:=lt_or_ge x2 1
    ·linarith only[f11_1,f30,tV]
    ·obtain lJ|lJ:=lt_or_ge x4 0
     ·linarith only[f33_1,f48,lJ]
     ·obtain BT|BT:=lt_or_ge x3 0
      ·obtain My|My:=lt_or_ge H 6
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30]
        ·obtain HM|HM:=lt_or_ge a 6
         ·linarith only[jR,f10,f11,jW,f20,f31,f33,f35,f3_1,f9,g2_1,tV,lJ,HM]
         ·linarith only[jR,f10,f11,kI,f19,f31,f35,f4_1,f9,tV,lJ,My,HM]
       ·obtain GD|GD:=lt_or_ge x1 3
        ·obtain f20|f20:=f20
         ·linarith only[f20,f30]
         ·linarith only[jR,f10,f11,kI,f20,f33,f35,f4_1,f9,g2_1,tV,lJ,My,GD]
        ·linarith only[jR,f10,f11,oK,kI,f19,f31,f35,f3_1,f4_1,f9,tV,lJ,GD]
      ·linarith only[jR,f10,f11,f12,kI,f19_1,f31,f35,f48,f4_1,f9,tV,lJ,BT]
   ·obtain NN|NN:=lt_or_ge x4 0
    ·linarith only[f33_1,f48,NN]
    ·linarith only[jR,f10,f13,oK,jW,f30,f31,f35,f48,f5,f9,NN]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain f30|f30|f30:=f30
    ·obtain h27|h27:=lt_or_ge ρ 0
     ·obtain NK|NK:=lt_or_ge x3 0
      ·obtain EB|EB:=lt_or_ge t 3
       ·linarith only[f19,f31,f6,f8,h27,EB]
       ·obtain Ki|Ki:=lt_or_ge x4 1
        ·linarith only[f19,f30,f33_1,f45,h27,Ki]
        ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,Ki]
      ·linarith only[f12,h27,NK]
     ·obtain OQ|OQ:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,OQ]
      ·linarith only[jR,f10,f13,jW,f30,f31,f35,f45,f5,f9,h27,OQ]
    ·linarith only[f30,f45]
    ·obtain Si|Si:=lt_or_ge x4 0
     ·linarith only[oK,f19,f33_1,f45,f7,Si]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f35,f45,f5,f9,Si]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain f30|f30|f30:=f30
    ·obtain MD|MD:=lt_or_ge ρ 0
     ·linarith only[f30,f45,f8,MD]
     ·obtain h34|h34:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h34]
      ·obtain h35|h35:=lt_or_ge x0 1
       ·linarith only[jR,f10,f13,jW,f19,f30,f31,f33,f35,f9,h34,h35]
       ·linarith only[jR,f10,f13,jW,f19,f36,f45,f5,f9,MD,h35]
    ·linarith only[oK,f30,f45,f7]
    ·obtain h36|h36:=lt_or_ge x4 0
     ·linarith only[oK,f19,f33_1,f45,f7,h36]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f33,f35,f5,f9,h36]
   ·linarith only[oK,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,oK,f19,f45,f6,f7,f8]
   ·obtain f30|f30|f30:=f30
    ·obtain h37|h37:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h37]
     ·obtain h38|h38:=lt_or_ge τ 1
      ·obtain h39|h39:=lt_or_ge ρ 0
       ·obtain h40|h40:=lt_or_ge x3 0
        ·obtain h41|h41:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h39,h41]
         ·obtain h42|h42:=lt_or_ge x4 1
          ·linarith only[f19,f30,f33_1,h38,h39,h42]
          ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,h42]
        ·linarith only[f12,h39,h40]
       ·linarith only[jR,f10,f13,jW,f30,f31,f35,f5,f9,h37,h38,h39]
      ·obtain h43|h43:=lt_or_ge x2 1
       ·linarith only[f11_1,h38,h43]
       ·obtain h44|h44:=lt_or_ge x3 0
        ·obtain h45|h45:=lt_or_ge a 6
         ·obtain f20|f20:=f20
          ·linarith only[f20,h38]
          ·linarith only[jR,f10,f11,jW,f20,f31,f33,f35,f4_1,f9,h37,h43,h45]
         ·linarith only[jR,f10,f11,kI,f19,f30,f31,f35,f4_1,f9,h37,h43,h45]
        ·linarith only[jR,f10,f11,f12,kI,f19_1,f31,f35,f45,f4_1,f9,h37,h43,h44]
    ·obtain h46|h46:=lt_or_ge x2 1
     ·linarith only[f11_1,f30,h46]
     ·obtain h47|h47:=lt_or_ge x4 0
      ·linarith only[f33_1,f45,h47]
      ·obtain h48|h48:=lt_or_ge x3 0
       ·obtain h49|h49:=lt_or_ge H 6
        ·obtain f20|f20:=f20
         ·linarith only[f20,f30]
         ·obtain h50|h50:=lt_or_ge a 6
          ·linarith only[jR,f10,f11,jW,f20,f31,f33,f35,f3_1,f9,g2_1,h46,h47,h50]
          ·linarith only[jR,f10,f11,kI,f19,f31,f35,f4_1,f9,h46,h47,h49,h50]
        ·obtain h51|h51:=lt_or_ge x1 3
         ·obtain f20|f20:=f20
          ·linarith only[f20,f30]
          ·linarith only[jR,f10,f11,kI,f20,f33,f35,f4_1,f9,g2_1,h46,h47,h49,h51]
         ·linarith only[jR,f10,f11,oK,kI,f19,f31,f35,f3_1,f4_1,f9,h46,h47,h51]
       ·linarith only[jR,f10,f11,f12,kI,f19_1,f31,f35,f45,f4_1,f9,h46,h47,h48]
    ·obtain h52|h52:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h52]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f33,f35,f5,f9,h52]
   ·obtain h53|h53:=lt_or_ge ρ 1
    ·obtain h54|h54:=lt_or_ge x2 1
     ·obtain f30|f30|f30:=f30
      ·obtain h55|h55:=lt_or_ge ρ 0
       ·obtain h56|h56:=lt_or_ge x3 0
        ·obtain h57|h57:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h55,h57]
         ·linarith only[jR,f10,jW,f19,f30,f31,f35,f45,f4_1,f6_1,f9,gdv,h54,h57]
        ·linarith only[f12,h55,h56]
       ·linarith only[jR,f10,f13,jW,f19,f30,f35,f45,f5,f9,gdv,h54,h55]
      ·linarith only[f11_1,f30,h54]
      ·linarith only[jR,f10,f13,oK,jW,f19,f30,f35,f45,f5,f9,h53]
     ·obtain h58|h58:=lt_or_ge x1 1
      ·linarith only[f11,oK,g2_1,h53,h54,h58]
      ·obtain h59|h59:=lt_or_ge ρ 0
       ·obtain h60|h60:=lt_or_ge x3 0
        ·obtain h61|h61:=lt_or_ge H 5
         ·linarith only[jR,f10,f11,f12_1,kI,f19,f31,f35,f45,f4_1,f9,h54,h60,h61]
         ·obtain h62|h62:=lt_or_ge ρ (-1)
          ·linarith only[jR,f10,f11,oK,kI,f19,f31,f35,f45,f4_1,f9,h54,h62]
          ·obtain h63|h63:=lt_or_ge a 5
           ·linarith only[f11,oK,h54,h59,h63]
           ·obtain h64|h64:=lt_or_ge x4 0
            ·linarith only[jR,f10,oK,kI,f19,f31,f45,f48,f4_1,f9,h59,h64]
            ·linarith only[jR,f10,kI,f19_1,f31,f33,f35,f4_1,f9,h62,h63,h64]
        ·linarith only[f12,h59,h60]
       ·obtain h65|h65:=lt_or_ge x2 2
        ·linarith only[jR,f10,oK,jW,f19,f31,f3_1,f48,f9,gdv,h58,h59,h65]
        ·linarith only[jR,f10,f11,oK,kI,f19,f31,f48,f4_1,f9,h53,h65]
    ·obtain f104|f104|f104:=f104
     ·obtain h66|h66:=lt_or_ge x2 2
      ·linarith only[jR,f10,f11_1,f13,jW,f19_1,f48,f5,f7,f9,h53,h66]
      ·linarith only[f104,f11,h66]
     ·linarith only[jR,f10,f104,oK,kI,f19,f31,f48,f4_1,f5,f9]
     ·linarith only[jR,f10,f104,oK,f19,f31,f48,f4_1,f5,f9,h53]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain f30|f30|f30:=f30
    ·obtain h67|h67:=lt_or_ge ρ 0
     ·obtain h68|h68:=lt_or_ge x3 0
      ·obtain h69|h69:=lt_or_ge t 3
       ·linarith only[f19,f31,f6,f8,h67,h69]
       ·obtain h70|h70:=lt_or_ge x4 1
        ·linarith only[f19,f30,f33_1,f45,h67,h70]
        ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,h70]
      ·linarith only[f12,h67,h68]
     ·obtain h71|h71:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h71]
      ·linarith only[jR,f10,f13,jW,f30,f31,f35,f45,f5,f9,h67,h71]
    ·linarith only[f30,f45]
    ·obtain h72|h72:=lt_or_ge x4 0
     ·linarith only[oK,f19,f33_1,f45,f7,h72]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f35,f45,f5,f9,h72]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain f30|f30|f30:=f30
    ·obtain h73|h73:=lt_or_ge ρ 0
     ·linarith only[f30,f45,f8,h73]
     ·obtain h74|h74:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h74]
      ·obtain h75|h75:=lt_or_ge x0 1
       ·linarith only[jR,f10,f13,jW,f19,f30,f31,f33,f35,f9,h74,h75]
       ·linarith only[jR,f10,f13,jW,f19,f36,f45,f5,f9,h73,h75]
    ·linarith only[oK,f30,f45,f7]
    ·obtain h76|h76:=lt_or_ge x4 0
     ·linarith only[oK,f19,f33_1,f45,f7,h76]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f33,f35,f5,f9,h76]
   ·linarith only[oK,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,oK,f19,f45,f6,f7,f8]
   ·obtain f30|f30|f30:=f30
    ·obtain h77|h77:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h77]
     ·obtain h78|h78:=lt_or_ge τ 1
      ·obtain h79|h79:=lt_or_ge ρ 0
       ·obtain h80|h80:=lt_or_ge x3 0
        ·obtain h81|h81:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h79,h81]
         ·obtain h82|h82:=lt_or_ge x4 1
          ·linarith only[f19,f30,f33_1,h78,h79,h82]
          ·linarith only[jR,f10,jW,f19,f30,f31,f33,f35,f4_1,f8,f9,h82]
        ·linarith only[f12,h79,h80]
       ·linarith only[jR,f10,f13,jW,f30,f31,f35,f5,f9,h77,h78,h79]
      ·obtain f20|f20:=f20
       ·linarith only[f20,h78]
       ·obtain h83|h83:=lt_or_ge x2 1
        ·linarith only[f11_1,h78,h83]
        ·linarith only[jR,f10,f11,kI,f20,f30,f31,f45,f48,f4_1,f6,f9,h83]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain h84|h84:=lt_or_ge x2 1
      ·linarith only[f11_1,f30,h84]
      ·linarith only[jR,f10,f11,oK,kI,f20,f31,f45,f48,f4_1,f6,f9,h84]
    ·obtain h85|h85:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h85]
     ·linarith only[jR,f10,f13,oK,jW,f30,f31,f33,f35,f5,f9,h85]
   ·obtain h86|h86:=lt_or_ge ρ 1
    ·obtain h87|h87:=lt_or_ge x2 1
     ·obtain f30|f30|f30:=f30
      ·obtain h88|h88:=lt_or_ge ρ 0
       ·obtain h89|h89:=lt_or_ge x3 0
        ·obtain h90|h90:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h88,h90]
         ·linarith only[jR,f10,jW,f19,f30,f31,f35,f45,f4_1,f6_1,f9,gdv,h87,h90]
        ·linarith only[f12,h88,h89]
       ·linarith only[jR,f10,f13,jW,f19,f30,f35,f45,f5,f9,gdv,h87,h88]
      ·linarith only[f11_1,f30,h87]
      ·linarith only[jR,f10,f13,oK,jW,f19,f30,f35,f45,f5,f9,h86]
     ·obtain h91|h91:=lt_or_ge x1 1
      ·linarith only[f11,oK,g2_1,h86,h87,h91]
      ·obtain h92|h92:=lt_or_ge ρ 0
       ·obtain h93|h93:=lt_or_ge x3 0
        ·obtain h94|h94:=lt_or_ge H 5
         ·linarith only[jR,f10,f11,f12_1,kI,f19,f31,f48,f4_1,f6,f9,h87,h93,h94]
         ·linarith only[jR,f10,f11,oK,kI,f19,f31,f48,f4_1,f6,f9,h87,h94]
        ·linarith only[f12,h92,h93]
       ·obtain h95|h95:=lt_or_ge x2 2
        ·linarith only[jR,f10,oK,jW,f19,f31,f3_1,f48,f6,f9,gdv,h91,h92,h95]
        ·linarith only[jR,f10,f11,oK,kI,f19,f31,f48,f4_1,f6,f9,h86,h95]
    ·obtain f104|f104|f104:=f104
     ·obtain h96|h96:=lt_or_ge x2 2
      ·linarith only[jR,f10,f11_1,f13,jW,f19,f48,f5,f6,f7,f9,h86,h96]
      ·linarith only[f104,f11,h96]
     ·obtain h97|h97:=lt_or_ge x2 3
      ·linarith only[f104,f11_1,h97]
      ·obtain h98|h98:=lt_or_ge x4 (-4)
       ·obtain h99|h99:=lt_or_ge φ 5
        ·linarith only[jR,f10,f13,oK,kI,f19,f45,f48,f5,f6,f9,h98,h99]
        ·obtain h100|h100:=lt_or_ge xC 5
         ·linarith only[oK,kI,f19,f45,f7,h100,h98]
         ·obtain h101|h101:=lt_or_ge x2 4
          ·linarith only[f11_1,oK,f19,f45,f7,h101,h98]
          ·obtain f108|f108|f108:=f108
           ·linarith only[f108,f11,h101]
           ·linarith only[jR,f10,f108,oK,kI,f19,f31,f48,f4_1,f5,f6,f9]
           ·linarith only[jR,f10,f108,f11,oK,f19,f31,f48,f4_1,f5,f6,f9,h101]
       ·linarith only[jR,f10,f11,oK,kI,f31,f33,f48,f4_1,f5,f6,f9,h97,h98]
     ·obtain h102|h102:=lt_or_ge x3 1
      ·obtain h103|h103:=lt_or_ge x4 (-2)
       ·linarith only[jR,f10,f104,f12_1,oK,f19,f31,f45,f48,f4_1,f6,f9,h102,h103]
       ·linarith only[jR,f10,f104,oK,f31,f33,f48,f5,f6,f7,f9,h103,h86]
      ·linarith only[jR,f10,f104,f12,oK,f19,f31,f48,f4_1,f5,f6,f9,h102]
 ·obtain f30|f30|f30:=f30
  ·obtain h104|h104:=lt_or_ge t 1
   ·obtain h105|h105:=lt_or_ge x4 0
    ·linarith only[jR,f10,f13,jW,f19,f31,f33_1,f36,f5,f7,f9,h105]
    ·linarith only[jR,f10,f13,jW,f19,f30,f33,f35,f5,f6,f9,h104,h105]
   ·obtain h106|h106:=lt_or_ge x1 1
    ·obtain f20|f20:=f20
     ·obtain h107|h107:=lt_or_ge ρ 0
      ·linarith only[f30,f8,g2_1,h106,h107]
      ·linarith only[jR,f10,jW,f19_1,f20,f30,f36,f5,f6_1,f9,h104,h107]
     ·linarith only[jR,f10,jW,f20,f31,f36,f4_1,f6_1,f8,f9,g2_1,h104,h106]
    ·obtain h108|h108:=lt_or_ge x3 0
     ·obtain h109|h109:=lt_or_ge y 1
      ·obtain h110|h110:=lt_or_ge t 2
       ·linarith only[f12_1,f13,f19,f31,f6,f8,h108,h110]
       ·obtain h111|h111:=lt_or_ge x1 2
        ·linarith only[f12_1,f31,f6_1,f8,g2_1,h108,h109,h110,h111]
        ·linarith only[jR,f10,f13,jW,f31,f36,f3_1,f4_1,f8,f9,h109,h111]
      ·obtain f20|f20:=f20
       ·obtain h112|h112:=lt_or_ge ρ (-1)
        ·obtain h113|h113:=lt_or_ge x4 2
         ·linarith only[f13,f30,f31,f33_1,h109,h112,h113]
         ·obtain h114|h114:=lt_or_ge a 6
          ·linarith only[f13,f19_1,f31,f8,h112,h114]
          ·obtain h115|h115:=lt_or_ge x1 3
           ·linarith only[g2_1,h114,h115]
           ·linarith only[jR,f10,f13,jW,f19_1,f31,f36,f3_1,f4_1,f8,f9,h115]
        ·obtain h116|h116:=lt_or_ge x0 1
         ·linarith only[jR,f10,f13,jW,f20,f30,f36,f9,h109,h116]
         ·linarith only[jR,f10,f13,jW,f20,f36,f3_1,f9,h106,h109,h112,h116]
       ·linarith only[f20,h109]
     ·linarith only[jR,f10,f12,f13,jW,f19_1,f31,f36,f3_1,f4,f9,h106,h108]
  ·linarith only[jR,f10,f13,jW,f19_1,f30,f31,f36,f4_1,f5,f9]
  ·obtain h117|h117:=lt_or_ge x4 0
   ·linarith only[jR,f10,f13,jW,f19,f31,f33_1,f36,f5,f7,f9,h117]
   ·obtain f20|f20:=f20
    ·obtain h118|h118:=lt_or_ge t 1
     ·linarith only[jR,f10,f13,oK,jW,f20,f30,f35,f5,f6,f9,h117,h118]
     ·linarith only[jR,f10,oK,jW,f19_1,f20,f30,f36,f5,f6_1,f9,h118]
    ·linarith only[jR,f10,f13,jW,f20,f30,f31,f35,f5,f8,f9,h117]
 ·obtain f30|f30|f30:=f30
  ·obtain h119|h119:=lt_or_ge y 1
   ·obtain h120|h120:=lt_or_ge t 1
    ·linarith only[jR,f10,f13,jW,f19,f30,f31,f36,f5,f6,f9,h120]
    ·obtain h121|h121:=lt_or_ge ρ 0
     ·linarith only[jR,f10,f13,jW,f31,f36,f4_1,f8,f9,h119,h121]
     ·linarith only[jR,f10,jW,f30,f31,f36,f5,f6_1,f9,h119,h120,h121]
   ·obtain f20|f20:=f20
    ·obtain h122|h122:=lt_or_ge x1 1
     ·obtain h123|h123:=lt_or_ge ρ 0
      ·linarith only[f30,f8,g2_1,h122,h123]
      ·linarith only[jR,f10,f13,jW,f20,f30,f36,f5,f9,h119,h123]
     ·linarith only[jR,f10,f13,jW,f19_1,f31,f36,f3_1,f4_1,f8,f9,h122]
    ·linarith only[f20,h119]
  ·linarith only[jR,f10,f13,jW,f19_1,f30,f31,f36,f4_1,f5,f9]
  ·obtain h124|h124:=lt_or_ge x4 0
   ·linarith only[f19,f31,f33_1,f7,h124]
   ·obtain f20|f20:=f20
    ·obtain h125|h125:=lt_or_ge t 1
     ·linarith only[jR,f10,f13,oK,jW,f20,f30,f35,f5,f6,f9,h124,h125]
     ·linarith only[jR,f10,oK,jW,f19_1,f20,f30,f36,f5,f6_1,f9,h125]
    ·linarith only[jR,f10,f13,oK,jW,f20,f30,f33,f35,f5,f9,h124]
theorem iwN{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=0):
 0<=437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(Ce 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+0:=by
 have hL:=ivZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSH s dv info lev)
 linarith only[hL]
theorem iKZ{j:ℕ}(lev:j=0) :
 a9E ⟨437757,497944,0,338678,-697940,745280,400002⟩ bde 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=iwJ s div info lev
  norm_num [bde,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwK s div info lev
  norm_num [bde,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwL s div info lev
  by_cases ap:(1:ℤ)<=a<;>norm_num [bde,tK.Qi,tK.node,KP.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=iwM s div info lev
  norm_num [bde,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwN s div info lev
  norm_num [bde,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
theorem iK9{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Pl W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:bde.total
  ((⟨437757,497944,0,338678,-697940,745280,400002⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  ado bde
   4200000 0 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ado
 simp only[bde,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def a9q:tK:=⟨7271588,4827139,393693,1782685,5679,728414,22467⟩
theorem iLa(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ)(hh:eAV H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+7271588:=by
 obtain⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,f22,f23,⟨_,f26_1⟩,f27,f28,_,_,_,_,f39,_,_,_,_,⟨f113,f113_1⟩,_,f104,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-7271589:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge x2 0
   ·linarith only[f13,f19,f26_1,f6,f7,h1]
   ·linarith only[jR,f10,f13,oK,jW,f19,f20,f22,f27,f4_1,f6_1,f9,h1]
 ·obtain f23|f23|f23:=f23
  ·linarith only[f20,f23]
  ·linarith only[jR,f10,f13,jW,kI,f20_1,f23,f28,f4_1,f5,f9]
  ·obtain f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39:=f39
   ·linarith only[f20,f39]
   ·linarith only[f13,f20_1,f39,f6,f7]
   ·linarith only[oK,f20,f39,f7]
   ·linarith only[oK,f20,f20_1,f39,f7]
   ·linarith only[f13,f19_1,f20,f39,f6,f7]
   ·linarith only[f13,oK,f20,f20_1,f39,f6,f7]
   ·linarith only[jR,f10,oK,jW,f19_1,f20,f23,f28,f39,f4_1,f9]
   ·obtain h2|h2:=lt_or_ge φ 2
    ·obtain h3|h3:=lt_or_ge τ 2
     ·obtain h4|h4:=lt_or_ge x1 1
      ·linarith only[f11_1,f20,h4]
      ·linarith only[f11,h3,h4]
     ·linarith only[jR,f10,oK,kI,f19_1,f39,f4_1,f5,f6_1,f9,h2,h3]
    ·obtain h5|h5:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,kI,f20_1,f23,f4_1,f9,h2,h5]
     ·obtain h6|h6:=lt_or_ge x3 (-1)
      ·obtain f104|f104|f104:=f104
       ·obtain h7|h7:=lt_or_ge x1 2
        ·linarith only[f113_1,f11_1,oK,f20_1,f7,h6,h7]
        ·linarith only[f104,f11,h7]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f23,f39,f4_1,f5,f6_1,f9]
       ·linarith only[jR,f10,f104,f113_1,oK,f20_1,f23,f39,f4_1,f5,f6_1,f9,h6]
      ·obtain h8|h8:=lt_or_ge t 1
       ·linarith only[jR,f10,f113,f13,jW,f19_1,f5,f6,f9,h2,h5,h6,h8]
       ·linarith only[jR,f10,f113,jW,kI,f19_1,f4_1,f6_1,f9,h2,h5,h6,h8]
   ·obtain h9|h9:=lt_or_ge φ 4
    ·obtain rR|rR:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,f20,f20_1,f23,f39,f4_1,f6_1,f9,rR]
     ·linarith only[jR,f10,oK,jW,f20_1,f23,f39,f5,f6_1,f9,rR,h9]
    ·obtain lW|lW:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,kI,f20_1,f23,f4_1,f9,lW,h9]
     ·obtain qG|qG:=lt_or_ge x3 (-1)
      ·linarith only[jR,f10,f113_1,oK,kI,f20_1,f23,f39,f4_1,f5,f6_1,f9,qG]
      ·obtain DW|DW:=lt_or_ge t 1
       ·linarith only[jR,f10,f113,f13,jW,f19_1,f5,f6,f9,lW,qG,DW,h9]
       ·linarith only[jR,f10,f113,jW,kI,f19_1,f4_1,f6_1,f9,lW,qG,DW,h9]
   ·linarith only[jR,f10,oK,jW,kI,f19_1,f23,f39,f4_1,f5,f9]
   ·obtain BO|BO:=lt_or_ge ρ 0
    ·linarith only[jR,f10,oK,jW,f19_1,f20,f23,f39,f4_1,f9,BO]
    ·linarith only[jR,f10,oK,jW,kI,f19_1,f23,f39,f5,f9,BO]
   ·obtain Gh|Gh:=lt_or_ge φ 3
    ·obtain Cl|Cl:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,f19_1,f20,f23,f39,f4_1,f9,Cl]
     ·obtain mD|mD:=lt_or_ge t 1
      ·linarith only[jR,f10,f13,jW,f19_1,f39,f5,f6,f9,Gh,Cl,mD]
      ·linarith only[jR,f10,jW,kI,f19_1,f39,f4_1,f6_1,f9,Gh,Cl,mD]
    ·obtain lO|lO:=lt_or_ge ρ 0
     ·linarith only[jR,f10,oK,jW,kI,f20_1,f23,f4_1,f9,Gh,lO]
     ·obtain sU|sU:=lt_or_ge x3 (-1)
      ·obtain f104|f104|f104:=f104
       ·linarith only[jR,f10,f104,f113_1,oK,kI,f20_1,f23,f39,f5,f9,sU]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f23,f39,f4_1,f5,f9]
       ·linarith only[jR,f10,f104,f113_1,oK,f20_1,f23,f39,f4_1,f5,f9,sU]
      ·obtain tV|tV:=lt_or_ge t 1
       ·linarith only[jR,f10,f113,f13,jW,f19_1,f5,f6,f9,Gh,lO,sU,tV]
       ·linarith only[jR,f10,f113,jW,kI,f19_1,f4_1,f6_1,f9,Gh,lO,sU,tV]
theorem iLf{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(Ce 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+7271588:=by
 have hL:=iLa _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4z s dv info lev)
 linarith only[hL]
theorem iLb(H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ)(hh:eAW H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+4827139:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,_,_,f24,f26,_,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,_,_,_,_,f45,_,_,⟨f111,_⟩,_,_,_,_,_,_,⟨gC,gC_1⟩,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,⟨g5,_⟩,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-4827140:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f24|f24:=f24
  ·obtain f26|⟨f26,f26_1⟩:=f26
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,f32_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge ρ (-1)
     ·obtain h3|h3:=lt_or_ge x1 2
      ·linarith only[f26,f8,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge x5 1
       ·linarith only[f13,f19,f26,f32_1,f6,f8,h2,h4]
       ·obtain h5|h5:=lt_or_ge x4 2
        ·linarith only[f19,f20,f24,f31_1,h2,h5]
        ·linarith only[jR,f10,f13,jW,f20,f20_1,f24,f31,f34,f4_1,f9,h5]
     ·obtain h6|h6:=lt_or_ge x3 0
      ·obtain h7|h7:=lt_or_ge a 2
       ·linarith only[f12_1,f26,f8,h6,h7]
       ·linarith only[jR,f10,f13,jW,f19,f20,f33,f4_1,f6_1,f9,h1,h2,h7]
      ·linarith only[jR,f10,f12,jW,f20,f20_1,f32,f33,f5,f6_1,f7,f9,h1,h6]
   ·linarith only[f20,f26_1]
  ·obtain f26|⟨f26,f26_1⟩:=f26
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[jR,f10,f12_1,jW,f19,f20,f24,f26,f34,f4_1,f9,h8]
    ·linarith only[jR,f10,f12,f13,jW,f19,f20,f34,f5,f7,f9,h8]
   ·linarith only[f20,f26_1]
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·obtain h9|h9:=lt_or_ge t 1
   ·obtain rR|rR:=lt_or_ge x5 0
    ·linarith only[f13,f20_1,f32_1,f6,f7,rR]
    ·obtain lW|lW:=lt_or_ge ρ 1
     ·linarith only[f13,f20,f20_1,f26,f6,lW,h9]
     ·obtain qG|qG:=lt_or_ge x3 1
      ·obtain DW|DW:=lt_or_ge x4 (-2)
       ·linarith only[f12_1,f13,f20_1,f26,f31_1,f6,qG,DW,h9]
       ·linarith only[jR,f10,f13,kI,f19_1,f31,f33,f5,f6,f9,rR,lW,DW,h9]
      ·linarith only[jR,f10,f12,f13,kI,f20_1,f26,f33,f5,f6,f9,rR,qG,h9]
   ·obtain BO|BO:=lt_or_ge x1 1
    ·obtain Gh|Gh:=lt_or_ge ρ 1
     ·obtain Cl|Cl:=lt_or_ge x4 0
      ·linarith only[f20_1,f26,f31_1,g2_1,BO,Gh,Cl]
      ·linarith only[jR,f10,jW,f19_1,f20,f34,f4_1,f6_1,f9,g2_1,g5,BO,Cl,h9]
     ·obtain mD|mD:=lt_or_ge x3 1
      ·obtain lO|lO:=lt_or_ge x6 1
       ·linarith only[jR,f10,kI,f19_1,f34,f5,f6_1,f7,f9,gC,Gh,lO,h9]
       ·linarith only[jR,f10,f12_1,f19_1,f26,f34,f4_1,f6_1,f9,g2_1,gC_1,BO,mD,lO,h9]
      ·obtain sU|sU:=lt_or_ge x2 4
       ·linarith only[jR,f10,f11_1,f12,kI,f19_1,f26,f34,f5,f6_1,f9,mD,sU,h9]
       ·obtain tV|tV:=lt_or_ge x6 2
        ·linarith only[f11,kI,gC,sU,tV]
        ·linarith only[jR,f10,kI,f19_1,f26,f3,f34,f4_1,f6_1,f9,gC_1,BO,tV,h9]
    ·obtain lJ|lJ:=lt_or_ge t 2
     ·obtain BT|BT:=lt_or_ge ρ 0
      ·linarith only[f13,f20,f20_1,f26,f6,lJ,BT]
      ·obtain My|My:=lt_or_ge x2 2
       ·linarith only[jR,f10,f11_1,f13,jW,f20_1,f34,f3_1,f4,f9,BO,BT,My]
       ·obtain HM|HM:=lt_or_ge x6 1
        ·linarith only[f11,kI,gC,My,HM]
        ·linarith only[jR,f10,f111,f13,kI,f20_1,f26,f34,f3_1,f9,gC_1,BO,lJ,HM]
     ·obtain GD|GD:=lt_or_ge x1 2
      ·obtain NN|NN:=lt_or_ge x5 1
       ·linarith only[f32_1,lJ,NN]
       ·obtain h27|h27:=lt_or_ge x3 0
        ·obtain NK|NK:=lt_or_ge τ 2
         ·obtain EB|EB:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,EB]
          ·linarith only[f11,NK,EB]
         ·linarith only[f12_1,f26,g2_1,GD,h27,NK]
        ·obtain Ki|Ki:=lt_or_ge x6 1
         ·linarith only[jR,f10,f12,kI,f19_1,f32,f33,f3_1,f6_1,f9,g2,gC,BO,NN,h27,Ki]
         ·obtain OQ|OQ:=lt_or_ge x4 (-3)
          ·obtain Si|Si:=lt_or_ge xC 5
           ·linarith only[kI,f20_1,f26,f31_1,g2,BO,OQ,Si]
           ·obtain MD|MD:=lt_or_ge x2 4
            ·linarith only[f11_1,f20_1,f26,f31_1,g2,BO,OQ,MD]
            ·linarith only[jR,f10,f11,kI,f19_1,f26,f32,f33,f3_1,f6_1,f9,g2_1,GD,NN,MD]
          ·linarith only[jR,f10,f19_1,f26,f31,f32,f33,f3_1,f6_1,f9,g2_1,gC_1,GD,NN,Ki,OQ]
      ·obtain f24|f24:=f24
       ·obtain h34|h34:=lt_or_ge t 3
        ·obtain h35|h35:=lt_or_ge x5 1
         ·linarith only[f32_1,lJ,h35]
         ·obtain h36|h36:=lt_or_ge x3 0
          ·obtain h37|h37:=lt_or_ge ρ (-1)
           ·linarith only[f13,f20,f20_1,f24,f6,h34,h37]
           ·obtain h38|h38:=lt_or_ge x4 0
            ·linarith only[f12_1,f13,f20_1,f24,f31_1,f6,h34,h36,h38]
            ·linarith only[jR,f10,f111,f13,jW,f19_1,f31,f33,f3_1,f9,GD,h34,h35,h37,h38]
          ·obtain h39|h39:=lt_or_ge x2 3
           ·linarith only[jR,f10,f11_1,f12,f13,kI,f20_1,f33,f3_1,f4,f9,GD,h34,h35,h36,h39]
           ·linarith only[jR,f10,f11,f111,f13,kI,f20_1,f24,f33,f3_1,f9,GD,h34,h35,h39]
        ·obtain h40|h40:=lt_or_ge x1 3
         ·obtain h41|h41:=lt_or_ge ρ (-1)
          ·linarith only[f20,f24,g2_1,h40,h41]
          ·obtain h42|h42:=lt_or_ge x3 0
           ·obtain h43|h43:=lt_or_ge x2 2
            ·linarith only[jR,f10,f11_1,jW,f19_1,f34,f3_1,f6_1,f9,g2,GD,h34,h41,h43]
            ·linarith only[f11,f12_1,f24,g2_1,h40,h42,h43]
           ·obtain h44|h44:=lt_or_ge x4 (-2)
            ·obtain h45|h45:=lt_or_ge ρ 1
             ·linarith only[f20_1,f24,f31_1,g2_1,h40,h44,h45]
             ·linarith only[jR,f10,kI,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h34,h40,h45]
            ·linarith only[jR,f10,f12,kI,f19_1,f31,f34,f3_1,f6_1,f9,g2_1,GD,h34,h42,h44]
         ·obtain h46|h46:=lt_or_ge t 4
          ·obtain h47|h47:=lt_or_ge x4 1
           ·obtain h48|h48:=lt_or_ge ρ (-1)
            ·linarith only[f13,f20_1,f24,f31_1,f6,h46,h47,h48]
            ·linarith only[jR,f10,f111,f13,kI,f20_1,f24,f34,f3_1,f9,h40,h46,h48]
           ·linarith only[jR,f10,f111,f13,jW,f20_1,f24,f31,f34,f3_1,f9,h40,h46,h47]
          ·obtain h49|h49:=lt_or_ge x1 4
           ·obtain h50|h50:=lt_or_ge x5 2
            ·linarith only[f32_1,h46,h50]
            ·obtain h51|h51:=lt_or_ge ρ (-2)
             ·linarith only[f20,f24,g2_1,h49,h51]
             ·obtain h52|h52:=lt_or_ge x4 1
              ·obtain h53|h53:=lt_or_ge x2 2
               ·linarith only[f11_1,f20_1,f24,f31_1,g2,h40,h52,h53]
               ·obtain h54|h54:=lt_or_ge x6 1
                ·linarith only[f11,kI,gC,h53,h54]
                ·linarith only[jR,f10,kI,f19_1,f24,f32,f33,f3_1,f6_1,f9,g2_1,gC_1,h49,h50,h54]
              ·linarith only[jR,f10,jW,f19_1,f31,f32,f33,f3_1,f6_1,f9,g2_1,h49,h50,h51,h52]
           ·obtain h55|h55:=lt_or_ge t 5
            ·linarith only[jR,f10,f111,f13,jW,kI,f20_1,f24,f34,f3_1,f9,h49,h55]
            ·obtain h56|h56:=lt_or_ge x1 5
             ·obtain h57|h57:=lt_or_ge x3 (-1)
              ·linarith only[jR,f10,jW,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,g4_1,h55,h56,h57]
              ·linarith only[jR,f10,f12,kI,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h55,h56,h57]
             ·obtain h58|h58:=lt_or_ge t 6
              ·linarith only[jR,f10,f111,f13,jW,kI,f20_1,f24,f34,f3_1,f9,h56,h58]
              ·obtain h59|h59:=lt_or_ge x1 6
               ·linarith only[jR,f10,jW,kI,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h58,h59]
               ·linarith only[jR,f10,f13,jW,kI,f20_1,f24,f34,f3_1,f4_1,f9,h59]
       ·linarith only[jR,f10,jW,kI,f20_1,f24,f26,f34,f3_1,f4_1,f9,GD]
  ·obtain h60|h60:=lt_or_ge x5 1
   ·linarith only[jR,f10,oK,jW,kI,f20_1,f26,f32_1,f34,f5,f6,f9,h60]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·linarith only[f20,f45]
    ·linarith only[f32,f45,h60]
    ·linarith only[oK,f20,f45,f7]
    ·linarith only[oK,f20,f20_1,f45,f7]
    ·linarith only[f19_1,f20,f32,f45,h60]
    ·linarith only[oK,f20,f32,f45,f7,h60]
    ·linarith only[jR,f10,oK,jW,f19_1,f20,f26,f33,f45,f4_1,f6_1,f9,h60]
    ·obtain h61|h61:=lt_or_ge φ 1
     ·linarith only[jR,f10,oK,jW,f19_1,f26,f45,f4_1,f5,f6_1,f9,h61]
     ·linarith only[jR,f10,oK,jW,kI,f20_1,f26,f4_1,f5,f9,h61]
    ·linarith only[jR,f10,oK,jW,kI,f20_1,f26,f45,f4_1,f5,f6_1,f9]
    ·linarith only[jR,f10,oK,jW,kI,f19_1,f26,f32,f45,f4_1,f6_1,f9,h60]
    ·linarith only[jR,f10,oK,jW,kI,f19_1,f26,f45,f4_1,f5,f9]
    ·linarith only[jR,f10,oK,jW,kI,f19_1,f26,f45,f4_1,f5,f9]
theorem iLg{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(Ce 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+4827139:=by
 have hL:=iLb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4A s dv info lev)
 linarith only[hL]
theorem iLc(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ)(hh:eAX H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0-728414*xA+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain⟨_,_,_,⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,_,⟨_,f42_1⟩,_,_,_,_,f48,f49,_,_,⟨f111,_⟩,_,_,f104,_,_,_,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,_,⟨_,g5_1⟩,_,_,_⟩:=hh
 by_contra! bad0
 have jR:0 <=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0+728414*xA-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=by clear*-bad0;omega
 obtain⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge t 1
   ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
    ·obtain h2|h2:=lt_or_ge x4 0
     ·linarith only[f13,f19,f36_1,f6,f7,h2]
     ·linarith only[jR,f10,f13,jW,f19,f20,f22,f26,f26_1,f37,f5,f9,h1,h2]
    ·linarith only[f13,f19,f26,f6,h1]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·obtain h4|h4:=lt_or_ge ρ 0
     ·linarith only[f22,f8,g2_1,h3,h4]
     ·linarith only[jR,f10,jW,f20,f20_1,f27,f38,f5,f6_1,f7,f9,h1,h4]
    ·obtain h5|h5:=lt_or_ge t 2
     ·obtain h6|h6:=lt_or_ge x3 1
      ·linarith only[f19,f20,f22,f35_1,g2,h3,h6]
      ·linarith only[jR,f10,f111,f13,jW,f20_1,f27,f35,f38,f3_1,f8,f9,h3,h5,h6]
     ·obtain h7|h7:=lt_or_ge x1 2
      ·obtain h8|h8:=lt_or_ge x4 1
       ·linarith only[f36_1,h5,h8]
       ·obtain h9|h9:=lt_or_ge x5 2
        ·linarith only[f19,f20,f22,f39_1,g2,h3,h5,h9]
        ·obtain rR|rR:=lt_or_ge H 2
         ·linarith only[jR,f10,jW,f20_1,f27,f37,f39,f4_1,f6_1,f8,f9,g2_1,rR,h7,h8,h9]
         ·linarith only[jR,f10,jW,f19,f20,f22,f27,f37,f3_1,f6_1,f9,g2_1,rR,h3,h8]
      ·obtain lW|lW:=lt_or_ge t 3
       ·linarith only[jR,f10,f111,f13,jW,f19,f20,f22,f27,f38,f3_1,f9,lW,h7]
       ·obtain qG|qG:=lt_or_ge x1 3
        ·linarith only[jR,f10,jW,f20,f20_1,f22,f27,f38,f3_1,f6_1,f9,g2_1,lW,qG]
        ·obtain DW|DW:=lt_or_ge t 4
         ·linarith only[jR,f10,f111,f13,jW,f19,f20,f22,f27,f38,f3_1,f9,qG,DW]
         ·linarith only[jR,f10,f13,jW,f20,f20_1,f22,f27,f38,f4_1,f6_1,f9,DW]
 ·obtain f28|f28|f28:=f28
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
    ·linarith only[f20,f49]
    ·linarith only[f13,f20_1,f49,f6,f7]
    ·linarith only[f20,f28,f49,f7]
    ·linarith only[f20,f20_1,f28,f49,f7]
    ·linarith only[f13,f19_1,f20,f49,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
    ·obtain BO|BO:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,BO]
     ·obtain Gh|Gh:=lt_or_ge t 5
      ·obtain Cl|Cl:=lt_or_ge x4 2
       ·linarith only[jR,f10,f11,jW,f19_1,f21,f27,f36_1,f38,f49,f4_1,f6,f9,BO,Cl]
       ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f37,f49,f4_1,f6,f9,BO,Gh,Cl]
      ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f38,f4_1,f6_1,f9,BO,Gh]
    ·obtain mD|mD:=lt_or_ge ρ 1
     ·obtain lO|lO:=lt_or_ge x5 1
      ·linarith only[f20_1,f21,f28,f39_1,f6,mD,lO]
      ·obtain sU|sU:=lt_or_ge a 2
       ·linarith only[f20,f28,mD,sU]
       ·obtain tV|tV:=lt_or_ge x1 1
        ·linarith only[g2_1,sU,tV]
        ·obtain lJ|lJ:=lt_or_ge x4 2
         ·linarith only[jR,f10,jW,kI,f20_1,f21,f27,f28,f36_1,f3_1,f49,f6,f9,tV,lJ]
         ·obtain BT|BT:=lt_or_ge ρ 0
          ·linarith only[jR,f10,jW,f19_1,f21,f27,f28,f37,f49,f4_1,f6_1,f9,lJ,BT]
          ·linarith only[jR,f10,kI,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,lJ,BT]
     ·obtain f104|f104|f104:=f104
      ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain My|My:=lt_or_ge x3 (-1)
        ·linarith only[f104,f20_1,f28,f35_1,f7,My]
        ·obtain HM|HM:=lt_or_ge t 1
         ·linarith only[f13,f20_1,f6,f7,HM]
         ·linarith only[jR,f10,kI,f19_1,f26,f26_1,f35,f49,f5,f6_1,f9,mD,My,HM]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f13,f20_1,f26,f48,f6]
        ·linarith only[f20,f26,f48,mD]
        ·linarith only[f20_1,f26,f48,mD]
        ·linarith only[f13,f19_1,f20,f26,f48,f6]
        ·linarith only[f13,f20,f20_1,f26,f48,f6,mD]
        ·obtain GD|GD:=lt_or_ge x3 0
         ·linarith only[jR,f10,kI,f19_1,f26,f27,f35_1,f48,f49,f4_1,f6_1,f9,mD,GD]
         ·linarith only[jR,f10,f13,jW,f19_1,f26,f27,f35,f49,f4_1,f6_1,f9,mD,GD]
        ·obtain NN|NN:=lt_or_ge x2 2
         ·obtain h27|h27:=lt_or_ge x3 0
          ·linarith only[f11_1,f20_1,f26,f35_1,mD,NN,h27]
          ·linarith only[jR,f10,f13,jW,f19_1,f26,f27,f35,f49,f4_1,f6_1,f9,mD,h27]
         ·linarith only[f104,f11,NN]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f104,f28,f48,f7]
       ·linarith only[f104,f20_1,f28,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f20_1,f21,f48,f6,f7]
       ·linarith only[jR,f10,f104,kI,f19_1,f27,f28,f48,f49,f4_1,f6_1,f9,mD]
       ·obtain NK|NK:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,NK]
        ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,NK]
      ·linarith only[jR,f10,f104,f19_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,mD]
    ·obtain EB|EB:=lt_or_ge ρ 1
     ·obtain Ki|Ki:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,Ki]
      ·obtain OQ|OQ:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,EB,Ki,OQ]
       ·obtain Si|Si:=lt_or_ge x4 2
        ·linarith only[jR,f10,jW,f20_1,f21,f27,f28,f36_1,f3_1,f49,f6,f9,EB,OQ,Si]
        ·obtain MD|MD:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,kI,f20_1,f21,f27,f28,f49,f4_1,f6_1,f9,Ki,MD]
         ·linarith only[jR,f10,kI,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,Si,MD]
     ·obtain f104|f104|f104:=f104
      ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain h34|h34:=lt_or_ge x3 (-1)
        ·linarith only[f104,f20_1,f28,f35_1,f7,h34]
        ·obtain h35|h35:=lt_or_ge t 1
         ·linarith only[f13,f20_1,f6,f7,h35]
         ·linarith only[jR,f10,kI,f19_1,f26,f26_1,f35,f49,f5,f6_1,f9,EB,h34,h35]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f13,f20_1,f26,f48,f6]
        ·linarith only[f20,f26,f48,EB]
        ·linarith only[f20_1,f26,f48,EB]
        ·linarith only[f13,f19_1,f20,f26,f48,f6]
        ·linarith only[f13,f20,f20_1,f26,f48,f6,EB]
        ·linarith only[jR,f10,f13,kI,f19_1,f26,f27,f48,f49,f4_1,f6_1,f9,EB]
        ·obtain h36|h36:=lt_or_ge x2 2
         ·linarith only[jR,f10,f11_1,f13,jW,f20_1,f26,f27,f49,f4_1,f6_1,f9,EB,h36]
         ·linarith only[f104,f11,h36]
      ·linarith only[jR,f10,f104,kI,f20_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9]
      ·linarith only[jR,f10,f104,f20_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,EB]
    ·obtain h37|h37:=lt_or_ge ρ 1
     ·obtain h38|h38:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h38]
      ·obtain h39|h39:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h37,h38,h39]
       ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f3_1,f49,f4_1,f9,h38,h39]
     ·linarith only[jR,f10,f13,kI,f19_1,f21,f27,f49,f5,f7,f9,h37]
    ·obtain h40|h40:=lt_or_ge ρ 1
     ·obtain h41|h41:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h41]
      ·obtain h42|h42:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h40,h41,h42]
       ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f3_1,f49,f4_1,f9,h41,h42]
     ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
      ·linarith only[jR,f10,f13,kI,f19_1,f21,f26_1,f49,f5,f7,f9,h40]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f13,f20_1,f26,f48,f6]
       ·linarith only[f20,f26,f48,h40]
       ·linarith only[f20_1,f26,f48,h40]
       ·linarith only[f13,f19_1,f20,f26,f48,f6]
       ·linarith only[f13,f20,f20_1,f26,f48,f6,h40]
       ·linarith only[jR,f10,f13,jW,f19_1,f26,f27,f48,f49,f4_1,f6_1,f9,h40]
       ·obtain h43|h43:=lt_or_ge x5 0
        ·linarith only[jR,f10,kI,f20_1,f21,f26,f27,f28,f48,f49,f4_1,f6,f9,h43]
        ·linarith only[jR,f10,f13,jW,f19_1,f26,f27,f39,f49,f4_1,f6_1,f9,h40,h43]
    ·obtain h44|h44:=lt_or_ge ρ 1
     ·obtain h45|h45:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h45]
      ·obtain h46|h46:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h44,h45,h46]
       ·obtain h47|h47:=lt_or_ge x4 2
        ·linarith only[jR,f10,jW,f20_1,f21,f27,f36_1,f3_1,f49,f4_1,f6,f9,h44,h46,h47]
        ·obtain h48|h48:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f49,f4_1,f9,h45,h48]
         ·linarith only[jR,f10,kI,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,h47,h48]
     ·obtain f104|f104|f104:=f104
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f20,f48,f7,h44]
       ·linarith only[f20_1,f48,f7,h44]
       ·linarith only[f13,f19_1,f20,f48,f6,f7]
       ·linarith only[f13,f20,f20_1,f48,f6,f7,h44]
       ·obtain h49|h49:=lt_or_ge x3 0
        ·linarith only[jR,f10,kI,f19_1,f27,f35_1,f48,f49,f4_1,f5,f6_1,f9,h44,h49]
        ·linarith only[jR,f10,f13,jW,f19_1,f27,f35,f49,f4_1,f5,f9,h44,h49]
       ·obtain h50|h50:=lt_or_ge x2 2
        ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
         ·obtain h51|h51:=lt_or_ge t 1
          ·linarith only[f13,f20_1,f6,f7,h51]
          ·linarith only[jR,f10,f11_1,jW,f19_1,f26,f26_1,f49,f5,f6_1,f9,h44,h50,h51]
         ·obtain h52|h52:=lt_or_ge x3 0
          ·linarith only[f11_1,f20_1,f26,f35_1,h44,h50,h52]
          ·linarith only[jR,f10,f13,jW,f19_1,f26,f27,f35,f49,f4_1,f9,h44,h52]
        ·linarith only[f104,f11,h50]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f104,f28,f48,f7]
       ·linarith only[f104,f20_1,f28,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f20_1,f21,f48,f6,f7]
       ·linarith only[jR,f10,f104,kI,f19_1,f21,f27,f48,f49,f4_1,f6_1,f9,h44]
       ·obtain h53|h53:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h53]
        ·linarith only[jR,f10,f11,kI,f19_1,f21,f27,f28,f49,f4_1,f5,f9,h53]
      ·linarith only[jR,f10,f104,f19_1,f21,f27,f28,f49,f4_1,f5,f9,h44]
   ·linarith only[jR,f10,f13,jW,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
   ·linarith only[jR,f10,f13,jW,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
  ·linarith only[f20,f28]
  ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
   ·linarith only[f20,f49]
   ·linarith only[f20_1,f28,f49,f6,f7]
   ·linarith only[oK,f20,f49,f7]
   ·linarith only[oK,f20,f20_1,f49,f7]
   ·linarith only[f19_1,f20,f28,f49,f6,f7]
   ·linarith only[oK,f20,f20_1,f28,f49,f6,f7]
   ·obtain h54|h54:=lt_or_ge x2 1
    ·linarith only[f11_1,f20,h54]
    ·obtain h55|h55:=lt_or_ge x1 2
     ·linarith only[jR,f10,f11,kI,f19_1,f27,f28,f38,f49,f4_1,f9,g2_1,h54,h55]
     ·linarith only[jR,f10,f11,oK,kI,f20_1,f27,f28,f38,f3_1,f4_1,f9,h54,h55]
   ·obtain h56|h56:=lt_or_ge x4 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[oK,f20,f48,f7]
      ·linarith only[oK,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[oK,f20,f20_1,f28,f48,f6,f7]
      ·obtain h57|h57:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h56,h57]
       ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f38,f5,f9,h57]
      ·obtain h58|h58:=lt_or_ge x5 0
       ·obtain h59|h59:=lt_or_ge x3 (-1)
        ·obtain f104|f104|f104:=f104
         ·linarith only[f104,oK,f20_1,f35_1,f7,h59]
         ·linarith only[jR,f10,f104,oK,kI,f19_1,f26,f26_1,f28,f49,f5,f9,g5_1,h56]
         ·linarith only[jR,f10,f104,oK,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,g5_1,h56,h59]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h58,h59]
       ·obtain h60|h60:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h56,h58,h60]
        ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f38,f5,f9,h60]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h56]
    ·obtain h61|h61:=lt_or_ge ρ 1
     ·obtain h62|h62:=lt_or_ge x5 1
      ·linarith only[oK,f20_1,f28,f39_1,f6,h61,h62]
      ·obtain h63|h63:=lt_or_ge H 3
       ·obtain h64|h64:=lt_or_ge x2 1
        ·linarith only[f11_1,f20,h64]
        ·linarith only[f11,f19_1,f28,f39,f6_1,h61,h62,h63,h64]
       ·obtain h65|h65:=lt_or_ge x1 1
        ·obtain h66|h66:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h66]
         ·linarith only[f11,oK,g2_1,h61,h65,h66]
        ·obtain h67|h67:=lt_or_ge x4 2
         ·linarith only[jR,f10,f111,oK,jW,f20_1,f27,f49,f9,g1,g5_1,h61,h63,h65,h67]
         ·obtain h68|h68:=lt_or_ge ρ 0
          ·linarith only[jR,f10,oK,jW,f19_1,f27,f28,f38,f49,f4_1,f6_1,f9,h68]
          ·obtain h69|h69:=lt_or_ge x2 2
           ·linarith only[jR,f10,f11_1,jW,f19_1,f27,f36,f37,f3_1,f4,f6_1,f9,h65,h67,h68,h69]
           ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f39,f49,f4_1,f6_1,f9,h62,h68,h69]
     ·obtain f104|f104|f104:=f104
      ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·linarith only[jR,f10,oK,kI,f19_1,f26,f26_1,f36,f49,f5,f6_1,f9,h56,h61]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f20_1,f26,f28,f48,f6]
        ·linarith only[f20,f26,f48,h61]
        ·linarith only[f20_1,f26,f48,h61]
        ·linarith only[f19_1,f20,f26,f28,f48,f6]
        ·linarith only[f20,f20_1,f26,f28,f48,f6,h61]
        ·linarith only[jR,f10,kI,f19_1,f26,f27,f28,f48,f49,f4_1,f6_1,f9,h61]
        ·obtain h70|h70:=lt_or_ge x2 2
         ·linarith only[jR,f10,f11_1,jW,f20_1,f26,f27,f28,f37,f4_1,f6_1,f9,h56,h61,h70]
         ·linarith only[f104,f11,h70]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f36,f48,h56]
       ·linarith only[f104,oK,f48,f7]
       ·linarith only[f104,oK,f20_1,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,oK,f20_1,f48,f6,f7]
       ·linarith only[jR,f10,f104,oK,kI,f19_1,f27,f48,f49,f4_1,f6_1,f9,h61]
       ·obtain h71|h71:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h71]
        ·obtain h72|h72:=lt_or_ge φ 7
         ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f49,f4_1,f5,f6_1,f9,h71,h72]
         ·linarith only[jR,f10,f11,oK,kI,f20_1,f27,f28,f4_1,f5,f9,h71,h72]
      ·linarith only[jR,f10,f104,oK,f19_1,f27,f28,f49,f4_1,f5,f6_1,f9,h61]
   ·obtain h73|h73:=lt_or_ge x4 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[oK,f20,f48,f7]
      ·linarith only[oK,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[oK,f20,f20_1,f28,f48,f6,f7]
      ·obtain h74|h74:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h73,h74]
       ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,g5_1,h73,h74]
      ·obtain h75|h75:=lt_or_ge x5 0
       ·obtain h76|h76:=lt_or_ge x3 (-1)
        ·linarith only[jR,f10,oK,kI,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,g5_1,h73,h76]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h75,h76]
       ·obtain h77|h77:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h73,h75,h77]
        ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,g5_1,h73,h77]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h73]
    ·obtain h78|h78:=lt_or_ge ρ 1
     ·obtain h79|h79:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h79]
      ·obtain h80|h80:=lt_or_ge x1 1
       ·linarith only[f11,oK,g2_1,h78,h79,h80]
       ·obtain h81|h81:=lt_or_ge x4 2
        ·linarith only[jR,f10,oK,jW,f20_1,f27,f28,f3_1,f49,f6,f9,g5_1,h78,h80,h81]
        ·obtain h82|h82:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,oK,kI,f20_1,f27,f28,f49,f4_1,f6_1,f9,h79,h82]
         ·linarith only[jR,f10,oK,kI,f20_1,f27,f28,f3_1,f49,f4_1,f6_1,f9,h80,h82]
     ·obtain f104|f104|f104:=f104
      ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·linarith only[jR,f10,oK,kI,f19_1,f26,f26_1,f36,f49,f5,f6_1,f9,h73,h78]
       ·linarith only[jR,f10,f104,kI,f20_1,f26,f27,f28,f49,f4_1,f6_1,f9,h78]
      ·linarith only[jR,f10,f104,oK,kI,f20_1,f27,f28,f49,f4_1,f5,f6_1,f9]
      ·linarith only[jR,f10,f104,oK,f20_1,f27,f28,f49,f4_1,f5,f6_1,f9,h78]
   ·obtain h83|h83:=lt_or_ge x4 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[jR,f10,oK,jW,kI,f19_1,f26,f26_1,f28,f49,f5,f9]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h83]
    ·obtain h84|h84:=lt_or_ge φ 8
     ·obtain h85|h85:=lt_or_ge x6 1
      ·linarith only[oK,f20_1,f36,f39_1,f42_1,f49,f7,h83,h84,h85]
      ·obtain h86|h86:=lt_or_ge ρ 1
       ·obtain h87|h87:=lt_or_ge x2 1
        ·linarith only[f11_1,f20,h87]
        ·obtain h88|h88:=lt_or_ge x1 1
         ·linarith only[f11,oK,g2_1,h86,h87,h88]
         ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f28,f3_1,f49,f4_1,f9,h87,h88]
       ·linarith only[jR,f10,jW,f19_1,f27,f36,f49,f4_1,f5,f6_1,f9,h83,h84,h86]
     ·obtain h89|h89:=lt_or_ge ρ 1
      ·obtain h90|h90:=lt_or_ge x1 1
       ·linarith only[jR,f10,oK,jW,f20_1,f27,f28,f4_1,f9,g2_1,h84,h89,h90]
       ·linarith only[jR,f10,oK,jW,kI,f20_1,f27,f28,f3_1,f4_1,f9,h84,h90]
      ·linarith only[jR,f10,oK,kI,f19_1,f27,f36,f49,f4_1,f5,f6_1,f9,h83,h89]
   ·obtain h91|h91:=lt_or_ge x4 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain h92|h92:=lt_or_ge x5 0
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f20_1,f28,f48,f6,f7]
       ·linarith only[oK,f20,f48,f7]
       ·linarith only[oK,f20,f20_1,f48,f7]
       ·linarith only[f19_1,f20,f28,f48,f6,f7]
       ·linarith only[oK,f20,f20_1,f28,f48,f6,f7]
       ·linarith only[f39_1,f48,h92]
       ·linarith only[jR,f10,oK,kI,f20_1,f26_1,f28,f48,f49,f5,f6,f7,f9,h92]
      ·linarith only[jR,f10,oK,jW,f19_1,f26,f26_1,f28,f39,f49,f5,f9,g5_1,h91,h92]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h91]
    ·obtain h93|h93:=lt_or_ge ρ 1
     ·obtain h94|h94:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h94]
      ·obtain h95|h95:=lt_or_ge x1 1
       ·linarith only[f11,oK,g2_1,h93,h94,h95]
       ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f28,f3_1,f49,f4_1,f9,h94,h95]
     ·linarith only[jR,f10,oK,kI,f19_1,f27,f28,f36,f49,f5,f6_1,f9,h91,h93]
   ·obtain h96|h96:=lt_or_ge x4 1
    ·obtain⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[oK,f20,f48,f7]
      ·linarith only[oK,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[oK,f20,f20_1,f28,f48,f6,f7]
      ·obtain h97|h97:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h96,h97]
       ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,h97]
      ·obtain h98|h98:=lt_or_ge x5 0
       ·obtain h99|h99:=lt_or_ge x3 (-1)
        ·obtain f104|f104|f104:=f104
         ·linarith only[f104,oK,f20_1,f35_1,f7,h99]
         ·linarith only[jR,f10,f104,oK,kI,f19_1,f26,f26_1,f28,f49,f5,f9]
         ·linarith only[jR,f10,f104,oK,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,h99]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h98,h99]
       ·obtain h100|h100:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h100,h96,h98]
        ·linarith only[jR,f10,jW,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,h100]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h96]
    ·obtain h101|h101:=lt_or_ge ρ 1
     ·obtain h102|h102:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h102]
      ·obtain h103|h103:=lt_or_ge x1 1
       ·linarith only[f11,oK,g2_1,h101,h102,h103]
       ·obtain h104|h104:=lt_or_ge x4 2
        ·linarith only[jR,f10,oK,jW,f20_1,f27,f28,f3_1,f49,f6,f9,g5_1,h101,h103,h104]
        ·obtain h105|h105:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f28,f49,f4_1,f9,h102,h105]
         ·linarith only[jR,f10,oK,kI,f19_1,f27,f28,f3_1,f49,f4_1,f9,h103,h105]
     ·obtain f104|f104|f104:=f104
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f36,f48,h96]
       ·linarith only[f20,f48,f7,h101]
       ·linarith only[f20_1,f48,f7,h101]
       ·linarith only[f19_1,f20,f36,f48,h96]
       ·linarith only[f20,f36,f48,f7,h101,h96]
       ·linarith only[jR,f10,kI,f19_1,f27,f28,f48,f49,f4_1,f5,f6_1,f9,h101]
       ·obtain h106|h106:=lt_or_ge x2 2
        ·linarith only[jR,f10,f11_1,jW,f19_1,f27,f28,f36,f49,f5,f6_1,f9,h101,h106,h96]
        ·linarith only[f104,f11,h106]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f36,f48,h96]
       ·linarith only[f104,oK,f48,f7]
       ·linarith only[f104,oK,f20_1,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,oK,f20_1,f48,f6,f7]
       ·linarith only[jR,f10,f104,kI,f19_1,f27,f28,f48,f49,f4_1,f6_1,f9,h101]
       ·obtain h107|h107:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h107]
        ·linarith only[jR,f10,f11,oK,kI,f19_1,f27,f28,f49,f4_1,f5,f9,h107]
      ·linarith only[jR,f10,f104,oK,f19_1,f27,f28,f49,f4_1,f5,f9,h101]
theorem iLh{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(Ce 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=iLc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4B s dv info lev)
 linarith only[hL]
theorem iLd(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ)(hh:eAY H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ-393693:=by
 obtain⟨_,_,_,_,_,f9,f10,_,f13,oK,jW,kI,⟨f19,_⟩,_,_,f27,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have jR:0 <=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ+393692:=by clear*-bad0;omega
 linarith only[jR,f10,f13,oK,jW,kI,f19,f27,f9,g1,g5_1]
theorem iLi{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(Ce 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-393693:=by
 have hL:=iLd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4C s dv info lev)
 linarith only[hL]
theorem iLe(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(hh:eAZ H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f20,f22,_,_,_,_,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,_,_,_,_,f47,_,_,⟨f111,f111_1⟩,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨g5,_⟩,_,_,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have jR:0 <=-1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1:=by clear*-bad0;omega
 obtain f22|f22:=f22
 ·obtain f20|f20:=f20
  ·obtain h1|h1:=lt_or_ge x4 1
   ·obtain h2|h2:=lt_or_ge x5 0
    ·linarith only[f13,f19,f34_1,f6,f7,h2]
    ·linarith only[jR,f10,f13,jW,f19,f20,f22,f33_1,f35,f5,f6_1,f9,h1,h2]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·linarith only[jR,f10,f13,jW,f19_1,f33,f36,f4_1,f8,f9,g2_1,h1,h3]
    ·obtain h4|h4:=lt_or_ge x5 1
     ·linarith only[jR,f10,f13,jW,f33,f34_1,f36,f3_1,f4,f6,f8,f9,h1,h3,h4]
     ·obtain h5|h5:=lt_or_ge x3 0
      ·obtain h6|h6:=lt_or_ge x4 2
       ·linarith only[jR,f10,jW,f20,f22,f33_1,f34,f35,f3_1,f4_1,f6_1,f9,h3,h4,h6]
       ·obtain h7|h7:=lt_or_ge x3 (-1)
        ·linarith only[jR,f10,f12_1,f13,jW,f19_1,f20,f22,f36,f4_1,f9,h7]
        ·obtain h8|h8:=lt_or_ge x6 4
         ·obtain h9|h9:=lt_or_ge a 5
          ·linarith only[jR,f10,f111_1,f13,jW,f19_1,f35,f3_1,f8,f9,g2_1,g5,h4,h6,h9]
          ·obtain rR|rR:=lt_or_ge ρ (-1)
           ·obtain lW|lW:=lt_or_ge a 6
            ·linarith only[f13,f22,f37_1,f6,f8,rR,lW,h8]
            ·linarith only[jR,f10,f13,jW,f19,f20,f36,f4_1,f9,g4,lW,h7]
           ·linarith only[jR,f10,f13,jW,f19,f20,f35,f4_1,f6_1,f9,rR,h4,h9]
         ·linarith only[jR,f10,f13,jW,f19_1,f20,f36,f37,f4_1,f6_1,f9,g4,h7,h8]
      ·linarith only[jR,f10,f12,jW,f19_1,f20,f34,f35,f3_1,f6_1,f9,g2,h3,h4,h5]
  ·obtain qG|qG:=lt_or_ge t 1
   ·obtain DW|DW:=lt_or_ge x5 0
    ·linarith only[f13,f19,f34_1,f6,f7,DW]
    ·obtain BO|BO:=lt_or_ge x3 1
     ·obtain Gh|Gh:=lt_or_ge x4 (-1)
      ·obtain Cl|Cl:=lt_or_ge xC 1
       ·linarith only[kI,f19,f22,f33_1,f7,Gh,Cl]
       ·obtain mD|mD:=lt_or_ge τ 3
        ·linarith only[f19,f22,f33_1,f7,Gh,mD]
        ·linarith only[f12_1,f13,f19,f22,f6,qG,BO,mD]
      ·obtain lO|lO:=lt_or_ge ρ 1
       ·linarith only[jR,f10,f13,oK,jW,f19,f35,f5,f6,f9,qG,DW,lO]
       ·linarith only[jR,f10,f13,jW,f20,f33,f35,f5,f6,f9,qG,DW,Gh,lO]
     ·obtain sU|sU:=lt_or_ge x2 3
      ·linarith only[jR,f10,f11_1,f12,f13,kI,f19,f35,f5,f7,f9,qG,DW,BO,sU]
      ·obtain tV|tV:=lt_or_ge ρ 3
       ·linarith only[f11,f13,f19,f22,f6,qG,sU,tV]
       ·obtain lJ|lJ:=lt_or_ge x3 2
        ·obtain BT|BT:=lt_or_ge xC 6
         ·linarith only[jR,f10,f13,kI,f19,f35,f5,f7,f9,qG,DW,tV,BT]
         ·linarith only[jR,f10,f13,f19,f22,f35,f5,f6,f9,g4_1,qG,DW,lJ,BT]
        ·linarith only[jR,f10,f12,f13,oK,kI,f19,f35,f5,f6,f9,qG,DW,lJ]
   ·obtain My|My:=lt_or_ge x1 1
    ·obtain HM|HM:=lt_or_ge ρ 1
     ·obtain GD|GD:=lt_or_ge x2 1
      ·obtain NN|NN:=lt_or_ge ρ 0
       ·linarith only[f20,f22,f8,g2_1,My,NN]
       ·linarith only[jR,f10,jW,f20,f36,f5,f6_1,f7,f9,gdv,qG,GD,NN]
      ·linarith only[f11,f20,f22,g2_1,My,HM,GD]
     ·obtain h27|h27:=lt_or_ge x3 1
      ·obtain NK|NK:=lt_or_ge x4 (-2)
       ·linarith only[f12_1,f19,f22,f33_1,g2_1,My,h27,NK]
       ·obtain EB|EB:=lt_or_ge x2 2
        ·linarith only[jR,f10,f11_1,jW,f20,f36,f5,f6_1,f7,f9,qG,HM,EB]
        ·linarith only[f11,f12_1,f20,f33,g2_1,My,h27,NK,EB]
      ·obtain Ki|Ki:=lt_or_ge x4 (-4)
       ·obtain OQ|OQ:=lt_or_ge xC 5
        ·linarith only[kI,f19,f22,f33_1,f7,Ki,OQ]
        ·obtain Si|Si:=lt_or_ge x2 4
         ·linarith only[f11_1,f19,f22,f33_1,f7,Ki,Si]
         ·obtain MD|MD:=lt_or_ge x7 2
          ·linarith only[f11,kI,gC,Si,MD]
          ·obtain h34|h34:=lt_or_ge ρ 4
           ·linarith only[jR,f10,f20,f22,f3,f36,f4_1,f6_1,f9,gC_1,qG,My,MD,h34]
           ·linarith only[jR,f10,kI,f20,f22,f36,f4_1,f6_1,f9,g2_1,qG,My,h34]
       ·obtain h35|h35:=lt_or_ge xC 4
        ·linarith only[jR,f10,f12,kI,f20,f33,f36,f5,f6_1,f9,qG,h27,Ki,h35]
        ·linarith only[jR,f10,f12,f20,f33,f36,f4_1,f6_1,f9,g2_1,qG,My,h27,Ki,h35]
    ·obtain h36|h36:=lt_or_ge t 2
     ·obtain h37|h37:=lt_or_ge ρ 1
      ·obtain h38|h38:=lt_or_ge x4 0
       ·linarith only[f13,f19,f22,f33_1,f6,h36,h37,h38]
       ·obtain h39|h39:=lt_or_ge x2 1
        ·linarith only[jR,f10,f111,f13,jW,f19,f22,f36,f3_1,f9,gdv,My,h36,h39]
        ·linarith only[f11,f13,f33,f6,h36,h37,h38,h39]
      ·obtain h40|h40:=lt_or_ge x3 1
       ·obtain h41|h41:=lt_or_ge x7 1
        ·linarith only[jR,f10,f13,kI,f19,f36,f3_1,f4,f9,gC,My,h37,h41]
        ·linarith only[jR,f10,f111,f12_1,f13,f19,f22,f36,f3_1,f9,gC_1,My,h36,h40,h41]
       ·obtain h42|h42:=lt_or_ge x2 4
        ·linarith only[jR,f10,f11_1,f12,f13,kI,f19,f36,f3_1,f4,f9,My,h40,h42]
        ·linarith only[jR,f10,f11,f111,f13,kI,f19,f22,f36,f3_1,f9,My,h36,h42]
     ·obtain h43|h43:=lt_or_ge x1 2
      ·obtain h44|h44:=lt_or_ge x5 1
       ·linarith only[f34_1,h36,h44]
       ·obtain h45|h45:=lt_or_ge x4 0
        ·obtain h46|h46:=lt_or_ge x6 0
         ·obtain h47|h47:=lt_or_ge x4 (-1)
          ·obtain h48|h48:=lt_or_ge x6 (-1)
           ·obtain h49|h49:=lt_or_ge x4 (-2)
            ·obtain h50|h50:=lt_or_ge x6 (-2)
             ·obtain h51|h51:=lt_or_ge x4 (-3)
              ·obtain h52|h52:=lt_or_ge x6 (-3)
               ·obtain h53|h53:=lt_or_ge x4 (-4)
                ·obtain h54|h54:=lt_or_ge x6 (-4)
                 ·linarith only[jR,f10,kI,f20,f22,f34,f35,f37_1,f3_1,f6_1,f9,g2_1,h43,h44,h54]
                 ·obtain h55|h55:=lt_or_ge xC 6
                  ·linarith only[kI,f19,f22,f33_1,g2,My,h53,h55]
                  ·linarith only[jR,f10,f20,f22,f33_1,f35,f37,f3_1,f6_1,f9,g2_1,h43,h44,h53,h54,h55]
                ·linarith only[f33,f37_1,h36,h52,h53]
               ·obtain h56|h56:=lt_or_ge ρ 2
                ·linarith only[f19,f22,f33_1,g2_1,h43,h51,h56]
                ·linarith only[jR,f10,kI,f20,f33_1,f35,f37,f3_1,f6_1,f9,g2_1,My,h44,h51,h52,h56]
              ·linarith only[f33,f37_1,h36,h50,h51]
             ·obtain h57|h57:=lt_or_ge x2 3
              ·linarith only[f11_1,f19,f22,f33_1,g2,My,h49,h57]
              ·linarith only[jR,f10,f11,kI,f20,f22,f36,f37,f3_1,f6_1,f9,g2_1,h43,h50,h57]
            ·linarith only[f33,f37_1,h36,h48,h49]
           ·obtain h58|h58:=lt_or_ge x7 1
            ·linarith only[kI,f19,f22,f33_1,g2,gC,My,h47,h58]
            ·linarith only[jR,f10,f20,f22,f35,f37,f3_1,f6_1,f9,g2_1,g8,gC_1,h43,h44,h48,h58]
          ·linarith only[f33,f37_1,h36,h46,h47]
         ·obtain h59|h59:=lt_or_ge xC 1
          ·linarith only[kI,f19,f22,f33_1,g2,My,h45,h59]
          ·obtain h60|h60:=lt_or_ge τ 3
           ·linarith only[f19,f22,f33_1,g2,My,h45,h60]
           ·obtain h61|h61:=lt_or_ge x2 2
            ·linarith only[f11_1,h60,h61]
            ·linarith only[jR,f10,f11,kI,f20,f22,f36,f37,f3_1,f6_1,f9,g2_1,h43,h46,h61]
        ·obtain h62|h62:=lt_or_ge x6 1
         ·linarith only[f33,f37_1,h36,h45,h62]
         ·obtain h63|h63:=lt_or_ge ρ 0
          ·linarith only[jR,f10,jW,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h43,h44,h63]
          ·linarith only[jR,f10,jW,f20,f33,f35,f37,f3_1,f6_1,f9,g2_1,h43,h44,h45,h62,h63]
      ·obtain h64|h64:=lt_or_ge t 3
       ·obtain h65|h65:=lt_or_ge x5 1
        ·linarith only[f34_1,h36,h65]
        ·obtain h66|h66:=lt_or_ge ρ 0
         ·linarith only[jR,f10,f111,f13,jW,f19,f22,f35,f3_1,f9,h43,h64,h65,h66]
         ·obtain h67|h67:=lt_or_ge x4 (-1)
          ·obtain h68|h68:=lt_or_ge x7 1
           ·linarith only[kI,f19,f22,f33_1,g2,gC,h43,h67,h68]
           ·linarith only[jR,f10,f111,f13,kI,f19,f22,f35,f3_1,f9,gC_1,h43,h64,h65,h68]
          ·linarith only[jR,f10,f111,f13,kI,f20,f33,f35,f3_1,f9,h43,h64,h65,h66,h67]
       ·obtain h69|h69:=lt_or_ge x1 3
        ·obtain h70|h70:=lt_or_ge x3 0
         ·obtain h71|h71:=lt_or_ge x6 2
          ·linarith only[f12_1,f19,f22,f37_1,g2_1,h64,h69,h70,h71]
          ·obtain h72|h72:=lt_or_ge x4 1
           ·linarith only[f12_1,f19,f22,f33_1,g2_1,h69,h70,h72]
           ·obtain h73|h73:=lt_or_ge ρ (-1)
            ·linarith only[f20,f22,f8,g2_1,h69,h73]
            ·linarith only[jR,f10,jW,f20,f33,f36,f3_1,f6_1,f9,g2_1,h64,h69,h72,h73]
         ·obtain h74|h74:=lt_or_ge x7 1
          ·linarith only[jR,f10,f12,kI,f20,f36,f3_1,f6_1,f9,g2,gC,h43,h64,h70,h74]
          ·obtain h75|h75:=lt_or_ge ρ 1
           ·linarith only[jR,f10,f20,f22,f36,f3_1,f6_1,f9,g2_1,gC_1,h64,h69,h74,h75]
           ·linarith only[jR,f10,kI,f20,f22,f36,f3_1,f6_1,f9,g2_1,h64,h69,h75]
        ·obtain h76|h76:=lt_or_ge t 4
         ·obtain h77|h77:=lt_or_ge x3 0
          ·obtain h78|h78:=lt_or_ge x4 1
           ·obtain h79|h79:=lt_or_ge x6 2
            ·obtain h80|h80:=lt_or_ge xC 1
             ·linarith only[kI,f19,f22,f33_1,g2,h69,h78,h80]
             ·linarith only[jR,f10,f111,f12_1,f13,f19,f22,f36,f3_1,f9,h69,h76,h77,h80]
            ·linarith only[f33_1,f37,h76,h78,h79]
           ·linarith only[jR,f10,f111,f13,jW,f19,f22,f33,f36,f3_1,f9,h69,h76,h78]
          ·linarith only[jR,f10,f111,f12,f13,kI,f19,f22,f36,f3_1,f9,h69,h76,h77]
         ·obtain h81|h81:=lt_or_ge x1 4
          ·obtain h82|h82:=lt_or_ge x5 2
           ·linarith only[f34_1,h76,h82]
           ·obtain h83|h83:=lt_or_ge ρ (-1)
            ·linarith only[jR,f10,jW,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h81,h82,h83]
            ·obtain h84|h84:=lt_or_ge x3 0
             ·obtain h85|h85:=lt_or_ge x7 1
              ·linarith only[jR,f10,kI,f20,f34,f35,f3_1,f6_1,f9,g2,gC,h69,h82,h83,h85]
              ·linarith only[f12_1,f20,f22,g2_1,g8,h81,h84,h85]
             ·linarith only[jR,f10,f12,kI,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h81,h82,h84]
          ·obtain h86|h86:=lt_or_ge t 5
           ·linarith only[jR,f10,f111,f13,jW,kI,f19,f22,f36,f3_1,f9,h81,h86]
           ·obtain h87|h87:=lt_or_ge x1 5
            ·obtain h88|h88:=lt_or_ge ρ (-2)
             ·linarith only[jR,f10,jW,f20,f22,f36,f3_1,f6_1,f9,g2_1,h86,h87,h88]
             ·linarith only[jR,f10,kI,f20,f22,f36,f3_1,f6_1,f9,g2_1,h86,h87,h88]
            ·obtain h89|h89:=lt_or_ge t 6
             ·linarith only[jR,f10,f111,f13,jW,kI,f19,f22,f36,f3_1,f9,h87,h89]
             ·linarith only[jR,f10,f13,jW,kI,f20,f22,f36,f4_1,f6_1,f9,h89]
 ·obtain h90|h90:=lt_or_ge ρ 1
  ·obtain h91|h91:=lt_or_ge x1 1
   ·obtain h92|h92:=lt_or_ge x2 1
    ·obtain h93|h93:=lt_or_ge ρ 0
     ·linarith only[oK,f8,g2_1,h91,h93]
     ·obtain h94|h94:=lt_or_ge x5 0
      ·linarith only[f13,f19,f34_1,f6,f7,h94]
      ·linarith only[jR,f10,f13,jW,f19,f35,f5,f6_1,f7,f9,gdv,h92,h93,h94]
    ·linarith only[f11,oK,g2_1,h90,h91,h92]
   ·obtain h95|h95:=lt_or_ge ρ 0
    ·linarith only[jR,f10,oK,jW,kI,f19,f22,f36,f4_1,f9,h95]
    ·obtain h96|h96:=lt_or_ge x2 2
     ·obtain h97|h97:=lt_or_ge x5 1
      ·linarith only[jR,f10,jW,f19,f22,f34_1,f36,f3_1,f4,f6,f9,h90,h91,h97]
      ·obtain h98|h98:=lt_or_ge x6 0
       ·linarith only[oK,f19,f22,f37_1,f6,h90,h98]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[jR,f10,jW,f19_1,f34,f35,f3_1,f4,f47,f6_1,f9,h91,h95,h97]
        ·linarith only[f34,f47,h97]
        ·linarith only[f47,f8,g2,h91,h95]
        ·linarith only[f19,f47,g2,h91,h95]
        ·linarith only[f19_1,f34,f47,f8,h97]
        ·linarith only[f34,f47,f8,g2,h91,h95,h97]
        ·obtain f20|f20:=f20
         ·linarith only[jR,f10,jW,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·linarith only[jR,f10,f13,jW,f20,f34,f35,f47,f4_1,f6_1,f9,h95,h97]
        ·obtain f20|f20:=f20
         ·linarith only[jR,f10,jW,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·linarith only[jR,f10,f11_1,jW,f20,f34,f37,f3_1,f47,f6_1,f9,h91,h95,h96,h97,h98]
        ·linarith only[jR,f10,f11_1,jW,f22,f37,f3_1,f4,f47,f6_1,f9,h91,h95,h96,h98]
        ·linarith only[jR,f10,f11_1,jW,f19_1,f22,f3_1,f47,f4_1,f9,h91,h95,h96]
        ·linarith only[jR,f10,f11_1,jW,f19_1,f22,f3_1,f4,f47,f9,h91,h95,h96]
        ·obtain f20|f20:=f20
         ·linarith only[jR,f10,jW,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·obtain h99|h99:=lt_or_ge x4 0
          ·linarith only[jR,f10,f11_1,jW,f20,f22,f33_1,f3_1,f47,f9,h91,h95,h96,h99]
          ·linarith only[jR,f10,f13,jW,f20,f33,f34,f47,f4_1,f6_1,f9,h95,h97,h99]
     ·linarith only[jR,f10,f11,oK,kI,f19,f22,f36,f4_1,f9,h90,h96]
  ·obtain h100|h100:=lt_or_ge x3 1
   ·obtain h101|h101:=lt_or_ge x4 (-2)
    ·obtain h102|h102:=lt_or_ge x1 1
     ·linarith only[f12_1,oK,f19,f33_1,g2_1,h100,h101,h102]
     ·obtain h103|h103:=lt_or_ge x4 (-3)
      ·linarith only[jR,f10,f12_1,oK,kI,f19,f22,f33_1,f36,f4_1,f9,h100,h103]
      ·obtain f20|f20:=f20
       ·linarith only[f19,f20,f33_1,f7,h101,h90]
       ·linarith only[jR,f10,kI,f20,f22,f33,f36,f3_1,f4_1,f9,h102,h103,h90]
    ·obtain f20|f20:=f20
     ·linarith only[jR,f10,f13,jW,f19,f20,f36,f5,f7,f9,h90]
     ·obtain h104|h104:=lt_or_ge x2 2
      ·obtain h105|h105:=lt_or_ge x4 (-1)
       ·linarith only[f11_1,f19,f33_1,f7,h104,h105,h90]
       ·linarith only[jR,f10,f11_1,f13,jW,f20,f33,f36,f5,f9,h104,h105,h90]
      ·linarith only[jR,f10,f11,f13,kI,f20,f33,f36,f4_1,f9,h101,h104,h90]
   ·obtain h106|h106:=lt_or_ge x4 (-4)
    ·obtain h107|h107:=lt_or_ge xC 5
     ·linarith only[oK,kI,f19,f33_1,f7,h106,h107]
     ·obtain h108|h108:=lt_or_ge x2 4
      ·linarith only[f11_1,oK,f19,f33_1,f7,h106,h108]
      ·obtain h109|h109:=lt_or_ge x7 2
       ·linarith only[f11,kI,gC,h108,h109]
       ·obtain h110|h110:=lt_or_ge ρ 4
        ·linarith only[jR,f10,oK,kI,f19,f22,f36,f4_1,f9,gC_1,h109,h110]
        ·obtain h111|h111:=lt_or_ge x2 6
         ·linarith only[jR,f10,f11_1,f13,f19,f36,f4,f5,f9,gC_1,h109,h110,h111]
         ·linarith only[jR,f10,f11,oK,kI,f19,f22,f36,f4_1,f5,f9,h111]
    ·obtain f20|f20:=f20
     ·linarith only[jR,f10,f12,f13,jW,f19,f20,f36,f5,f7,f9,h100]
     ·obtain h112|h112:=lt_or_ge xC 4
      ·obtain h113|h113:=lt_or_ge x2 3
       ·linarith only[jR,f10,f11_1,f12,f13,kI,f19,f36,f5,f7,f9,h100,h113]
       ·linarith only[f11,kI,h112,h113]
      ·obtain h114|h114:=lt_or_ge t 1
       ·obtain h115|h115:=lt_or_ge x2 3
        ·linarith only[jR,f10,f12,f13,f19,f36,f5,f7,f9,gdv,h100,h112,h115]
        ·linarith only[jR,f10,f11,f13,kI,f20,f33,f36,f5,f6,f9,h106,h114,h115]
       ·obtain h116|h116:=lt_or_ge x1 1
        ·linarith only[jR,f10,f12,f20,f33,f36,f4_1,f6_1,f9,g2_1,h100,h106,h112,h114,h116]
        ·linarith only[jR,f10,f12,kI,f20,f22,f33,f36,f3_1,f4_1,f9,h100,h106,h116]
theorem iLj{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)
 (info:aa8 j a ρ τ y t φ)(lev:j=1) :
 0<=372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(Ce 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+0:=by
 have hL:=iLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4D s dv info lev)
 linarith only[hL]
theorem i4x{j:ℕ}(lev:j=1) :
 a9E ⟨372223,1022216,0,133334,-1222216,1566656,200003⟩ a9q 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=iLf s div info lev
  norm_num [a9q,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLg s div info lev
  norm_num [a9q,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLh s div info lev
  by_cases ap:(1:ℤ)<=a<;>norm_num [a9q,tK.Qi,tK.node,KP.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=iLi s div info lev
  norm_num [a9q,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLj s div info lev
  norm_num [a9q,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
theorem i4y{W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Pl W A R H Y₀ S U C B)(uc:4*U<=W+n0+n1)
 (paid:a9q.total
  ((⟨372223,1022216,0,133334,-1222216,1566656,200003⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  ado a9q
   4200003 0 W n0 n1 v den E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ado
 simp only[a9q,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
