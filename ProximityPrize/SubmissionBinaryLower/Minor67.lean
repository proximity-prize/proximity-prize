import ProximityPrize.SubmissionBinaryLower.Levels67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]

def det67 (a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)

theorem detBound67 {a b c d f g:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m):
 (det67 a b c d f g).natDegree≤4*m:=by
 have pair {w x y z:F[X]} (dw:w.natDegree≤m) (dx:x.natDegree≤m)
   (dy:y.natDegree≤m) (dz:z.natDegree≤m):(w*x-y*z).natDegree≤m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply (natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (pair da df db dd)
    (pair db dg dc df)) (by omega)))
 rw[natDegree_pow]
 have:=pair da dg dc dd
 omega

theorem formLive67 {a b c p e:F[X]} (cp:IsCoprime e p)
 (hp:246≤p.natDegree) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro eq
 have h (x:F[X]) (dx:x.natDegree≤22) (w:p∣x):x=0:=by
  by_contra nzx
  have:=natDegree_le_of_dvd w nzx
  omega
 have zc:c=0:=h _ dc ((show IsCoprime p (e^2) from cp.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination eq⟩)
 rw[zc,zero_mul,add_zero] at eq
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have small:a*p+b*e=0:=by
  apply mul_left_cancel₀ pn
  linear_combination eq
 have zb:b=0:=h _ db (cp.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination small⟩)
 rw[zb,zero_mul,add_zero] at small
 have za:=(mul_eq_zero.mp small).resolve_right pn
 exact nz.elim (· za) (fun u=>u.elim (· zb) (· zc))

theorem detLive67 {a b c d f g h p e:F[X]} (cp:IsCoprime e p) (en:e≠0)
 (hp:246≤p.natDegree) (dp:p.natDegree≤269) (de:e.natDegree≤269) (dh:h.natDegree=512)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0)
 (eq:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 det67 a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2
 have live:A≠0:=formLive67 cp hp db dc nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have gap {u v:F[X]} (dv:v.natDegree<512) (we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un hn
  rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d
  omega
 by_cases az:a=0
 ·have lowB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have sz:=natDegree_mul live hn
  unfold A at sz
  rw[eq_neg_of_add_eq_zero_left eq,natDegree_neg] at sz
  have bz:b=0:=by
   by_contra bn
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
   rw[az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only [A,az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using live)) en] at sz
   have d1:=natDegree_mul bn pn
   have d2:(c*e).natDegree≤c.natDegree+e.natDegree:=natDegree_mul_le
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at sz
   omega
  have cn: c≠0:=(nz.resolve_left (not_not.mpr az)).resolve_left (not_not.mpr bz)
  have dn:d≠0:=by
   intro dz
   have short:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ en
    rw[az,dz] at eq
    linear_combination eq
   have gv:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> omega
   have zw:=gap gv short
   rw[bz,zero_mul,zero_add] at zw
   exact (mul_ne_zero cn en) zw
  simp [det67,az,bz,cn,dn]
 have large:512≤(a*h+d).natDegree:=by
  have dg':=natDegree_mul az hn
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d
 let Q:=a*g-c*d
 have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A
  linear_combination a*eq
 intro zero
 have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A
  unfold det67 at zero
  linear_combination a*e^2*zero
 have nzp:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero
   simpa only [z,zero_mul,sub_zero] using zero
  have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
  have nz:=mul_ne_zero (neg_ne_zero.mpr ne) live
  rw[←rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
  exact nz rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have link:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ live
  change P^2*e*A= -(a*h+d)*u*A
  linear_combination e*fac+u*rel
 have degp:P.natDegree≤44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
 have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
 rw[←link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
