import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace AstraLog6430

variable {P i b v kd r e w a G c : ℤ}

theorem even51Lower (lim : P=128) (st : EvenReal48 P i b v kd r e w a G c)
    {ρ : ℤ} (nn : 0 ≤ ρ) (rb : 8*kd-4*w-34-31*i ≤ ρ) :
    0*v-289*i+43*b ≤ 139*kd+117*r-149*w-100*e+42*c+293*(if 0<G then e else 0)+5*ρ := by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
  have pos : 0 < P := by omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · suffices z : 0*v-289*i+43*b ≤ 139*kd+117*r-149*w-100*e+42*c+5*ρ by split <;> omega
    rcases split48 pos hm with ht|ht|ht
    · clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
      have kv : kd < 0 ∨ kd = 0 ∨ (0 < kd ∧ v = 0) ∨ (2 ≤ kd ∧ v = 1) := by omega
      rcases kv with z|z|z|z <;> omega
    · linarith only [ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
    linarith only [ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  have gp : 0 < G := by omega
  have src := sg gp
  rw [ite_eq_left gp]
  clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
  rcases gr with ge|⟨gg,gc⟩
  · rcases splitU48 pos hm with ht|ht|ht
    · linarith only [ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
    · let x := 5*r-4*P
      have lo : 3*a-3*i+4*v+b ≤ x := by unfold x; linarith only [ge,ht,we,so]
      have rng : (e=0 ∧ (x=8 ∨ 18≤x)) ∨ (e=1 ∧ 3≤x) := by
        unfold x at *
        clear * - lo lim er ii bi bn vn iv en eu an src
        by_cases ey : e=1 <;> omega
      have cut : 5*(0*v-289*i+43*b+(-193)*e) ≤
          (-9)*P+544*x-1440*a := by
        clear * - ii bi bn vn iv en eu an av lo src lim rng
        clear_value x
        rcases rng with ⟨ez,ze|ze⟩|⟨ez,ze⟩ <;> by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
      unfold x at cut
      linarith only [ht,cut,we,ge,cn,nn]
    let y := 3*r-2*P
    have yl : a-i+4*v ≤ y := by unfold y; linarith only [ge,we,wu]
    have yh : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [ge,we,wp]
    have rng : (e=0 ∧ (y=2 ∨ y=8 ∨ y=14 ∨ 20≤y)) ∨ (e=1 ∧ (y = -1 ∨ 5≤y)) := by
      unfold y at *
      clear * - yl lim ii iv vn an er eu en
      by_cases ey : e=1 <;> omega
    have cut : 6*(0*v-(134)*i+43*b+(-193)*e+170) ≤
        (11)*P+1288*y-2088*a := by
      clear * - ii bi bn vn iv en eu an av yl yh src lim rng
      clear_value y
      rcases rng with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze|ze⟩ <;> by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
    unfold y at cut
    linarith only [ht,cut,we,ge,cn,rb]
  by_cases ez : e = 0
  · by_cases wr : w = 2*r
    · have ha : a = 0 := by clear * - wp we ez wr er ii vn src iv en an; omega
      linarith only [we,wr,ha,ez,nn,gc,ii,vn,bn,bi,src,so,rn]
    have ww : w ≤ 2*r-1 := by omega
    linarith only [lim,nn,gg,gc,ii,bn,bi,vn,iv,en,eu,src,ez,so,we,ww,wp,an]
  have ey : e = 1 := by omega
  linarith only [lim,nn,gg,gc,ii,bn,bi,vn,iv,ey,so,we,wu,wp,an]

end AstraLog6430
