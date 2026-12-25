import ProximityPrize.SubmissionBinaryLower.Rise67
import ProximityPrize.SubmissionBinaryLower.Height67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem small67 {p e a b c:F[X]} (hp:246≤p.natDegree) (en:e≠0)
 (gap:e.natDegree+8≤p.natDegree) (sz:(a*p^2+b*p*e+c*e^2).natDegree≤48)
 (db:b.natDegree≤6) (dc:c.natDegree≤6):a=0 ∧ b=0:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have cg:(c*e^2).natDegree≤c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have az:a=0:=by
  by_contra an
  have atp:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at atp
  have bt:(b*p*e).natDegree≤b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have lt:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt lt] at sz
  omega
 refine ⟨az,?_⟩
 by_contra bn
 have bt:=natDegree_mul (mul_ne_zero bn pn) en
 rw[natDegree_mul bn pn] at bt
 rw[az,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sz
 omega

theorem squeeze67 [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=512) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0 ∧ b=0 ∧ 246≤p.natDegree ∧ d.natDegree≤6 ∧ f.natDegree≤6 ∧ g.natDegree≤6 ∧
 ∃M:F[X],M≠0 ∧ c^64=e*M ∧ ∀x:F,M.rootMultiplicity x≤2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain ⟨ns,an,bn,cn,eq⟩:=slices67 s a b c
 obtain ⟨ts,dn,fn,gn,_⟩:=slices67 s d f g
 have nn:N≠0:=by intro z;obtain ⟨r,u,v⟩:=eq z;exact nz.elim (· r) (fun h=>h.elim (· u) (· v))
 have grow:N.natDegree+8≤(y*N+T).natDegree:=rise67 s ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8≤p.natDegree:=by omega
 have hp:246≤p.natDegree:=by omega
 have live:=detLive67 cp en hp dp de dh da db dc dd df dg nz low
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨cap,bound⟩:=height67 (m:=m) (M:=M) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) live prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree≤269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add de bound)
 have td:T.natDegree≤301+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m≤6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree≤269+8*m at nd
  change (d^64*l^2+f^64*l+g^64).natDegree≤301+8*m at td
  have r:64*m≤365+8*m:=by clear * - an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sd:=natDegree_mul (formLive67 cp hp db dc nz) hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at sd
 have boundB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain ⟨za,zb⟩:=small67 (a:=a) (b:=b) (c:=c) hp en gap (by omega) (by omega) (by omega)
 refine ⟨za,zb,hp,by omega,by omega,by omega,M,mn,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
