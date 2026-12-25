import ProximityPrize.SubmissionBinaryLower.Tower67
set_option linter.all false

set_option Elab.async false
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
