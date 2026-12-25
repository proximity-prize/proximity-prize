import ProximityPrize.SubmissionBinaryLower.SplitCubic67
set_option linter.all false

set_option Elab.async false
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
