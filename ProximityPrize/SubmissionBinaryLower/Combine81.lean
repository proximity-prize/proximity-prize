import ProximityPrize.SubmissionBinaryLower.UnitU73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6900
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
theorem combine81 (flatStop81:∀{F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F] (η:BF64 →+* F) {a b c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(bz:b=0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a b c d f g≠0)(prim:bil a b c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))),False) (asStop81:∀{F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F] (η:BF64 →+* F) {a b c d f g e p:F[X]}
 (da:a.natDegree≤53)(db:b.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (bn:b≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a b c d f g≠0)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0),False):Balanced81:=by
 intro F _ _ _ _ η e p a b c d f g cp en top dp deHi deLo close da db dc dd df dg nz sep prim low high
 let l:=linear η anF
 let y:=linear η akR
 let h:=linear η aph
 have s:Shape l y:=unt η
 have dh:h.natDegree=2048:=bHJ η
 have dl:∀x:F,(derivative l).eval x≠0:=by
  obtain⟨u,un,du⟩:=u1v η
  intro x;unfold l;rw[du,eval_C];exact un
 let A:=a*p^2+b*p*e+c*e^2
 have akD:A≠0:=by
  intro eq
  unfold A at eq
  have za:a=0:=by
   by_contra no
   have ed:e∣a:=(show IsCoprime e (p^2) from cp.pow_right).dvd_of_dvd_mul_right
    ⟨-(b*p+c*e),by linear_combination eq⟩
   have:=natDegree_le_of_dvd ed no
   omega
  have zb:b=0:=by
   have deq:b*p+c*e=0:=by
    apply mul_right_cancel₀ en
    rw[za] at eq
    linear_combination eq
   by_contra no
   have :=natDegree_le_of_dvd (cp.dvd_of_dvd_mul_right (show e∣b*p from ⟨-c,by linear_combination deq⟩)) no
   omega
  exact nz.elim (· za) (· zb)
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have small:A.natDegree+2048<=200+2*(e.natDegree+53):=by
  have bd:(d*p^2+f*p*e+g*e^2).natDegree<=200+2*(e.natDegree+53):=by
   apply(natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply(Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have hA:=natDegree_mul akD hn
  change A*h+(d*p^2+f*p*e+g*e^2)=0 at low
  rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at hA
  omega
 have az:a≠0:=by
  intro z
  have ea:e∣A:=⟨b*p+c*e,by unfold A;rw[z];ring⟩
  have :=natDegree_le_of_dvd ea akD
  omega
 have detn:A67.baf a b c d f g≠0:=by
  have large:2048<=(a*h+d).natDegree:=by
   have dg':=natDegree_mul az hn
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
   omega
  let P:=a*f-b*d
  let Q:=a*g-c*d
  have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
   unfold P Q A
   linear_combination a*low
  intro zero
  have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
   unfold P Q A
   unfold A67.baf at zero
   linear_combination a*e^2*zero
  have nzp:P≠0:=by
   intro z
   have q:Q^2=0:=by
    change Q^2-P*(b*g-c*f)=0 at zero
    simpa only [z,zero_mul,sub_zero] using zero
   have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
   have nz:=mul_ne_zero (neg_ne_zero.mpr ne) akD
   rw[<-rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
   exact nz rfl
  let u:=a*P*p+(b*P-a*Q)*e
  have link:P^2*e= -(a*h+d)*u:=by
   apply mul_right_cancel₀ akD
   change P^2*e*A= -(a*h+d)*u*A
   linear_combination e*fac+u*rel
  have degp:P.natDegree<=400:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
     (by omega)) (natDegree_mul_le.trans (by omega)))
  have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
  have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
  rw[<-link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
  omega
 let N:=a^32*l^2+b^32*l+c^32
 let T:=d^32*l^2+f^32*l+g^32
 obtain⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have nn:N≠0:=fun h=>az (eq h).1
 change p*N=e*(y*N+T) at high
 obtain⟨M,mx⟩:=cp.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,high⟩)
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
   (max (max d.natDegree f.natDegree) g.natDegree)
 obtain⟨_,bound⟩:=ihj (m:=m) (M:=M)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
   detn prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩ ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree<=1202+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add deHi bound)
 have td:T.natDegree<=1247+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact(natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m52:m<=53:=by
  change (a^32*l^2+b^32*l+c^32).natDegree<=1202+8*m at nd
  change (d^32*l^2+f^32*l+g^32).natDegree<=1247+8*m at td
  have h:32*m<=1279+8*m:=by clear*-an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 unfold m at m52
 by_cases bz:b=0
 ·exact flatStop81 η (by omega) (by omega) (by omega) (by omega) (by omega) az bz
   (sep.resolve_left (not_not.mpr bz)) en cp detn prim top dp deHi deLo low high
 exact asStop81 η (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   bz en cp detn low
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
