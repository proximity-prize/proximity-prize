import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6300
namespace AstraLog6430

variable {P i b v kd r e w a G c : ℤ}

theorem evenCommon49 (hP:128≤ P) (mP:P%3≠0) (st:EvenReal48 P i b v kd r e w a G c) :
    (12*v-10*i+2*b ≤ 4*kd+3*r-4*w-e+c) ∧
    (9*v-8*i+6*b ≤ 4*kd+3*r-4*w+c+5*(if 0< G then e else 0)) := by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
  have pos : 0< P := by omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · have jt : 0≤(if 0< G then e else 0) := by split <;> omega
    rcases split48 pos hm with ht|ht|ht
    · clear * - ii bi bn vn iv en eu er rn kn so hw jt cn ht
      by_cases vv:v=1
      · by_cases rr:3≤ r
        · omega
        interval_cases r <;> omega
      by_cases iz:i=1
      · by_cases bb:b=1 <;> omega
      omega
    · constructor <;> linarith only [ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,jt]
    constructor <;> linarith only [ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,jt]
  have gp:0< G := by omega
  rw [ite_eq_left gp]
  have src:=sg gp
  let y:=3*r-2*G
  have hy : a-i+4*v≤ y := by unfold y; linarith only [we,wu]
  have hz : 5*a+2*e-5*i-2≤3*y := by unfold y; linarith only [we,wp]
  have py : (y-e)%2=0 := by unfold y; clear * - er; omega
  rcases gr with ge|⟨gg,gc⟩
  · rcases gap47 pos hm with lo|hi
    · have r1:4*v+b+3*a-3*i≤5*r-4*G:=by linarith only [we,so,lo,ge]
      have r2 : e≤5*r-4*G+3*i-4*v-b-2*a+i := by
        clear * - r1 er ii bi bn iv vn an en eu
        by_cases iz:i=1
        · omega
        omega
      constructor <;> linarith only [r1,r2,we,so,vn,cn,bn,bi,ii,src,en,an]
    have my:y%3≠0 := by unfold y; clear * - mP ge; omega
    have low:12*v-10*i+2*b≤5*y-8*a-e ∧ 9*v-8*i+6*b≤5*y-8*a+5*e := by
      clear * - hy hz py an av ii bi bn vn iv en eu my src
      clear_value y
      by_cases vv:v=1
      · have :=av vv; omega
      by_cases ie:i=1
      · by_cases bb:b=1 <;> omega
      by_cases aa:a≤10
      · interval_cases a <;> by_cases ey:e=1 <;> omega
      omega
    unfold y at low
    constructor <;> linarith only [low.1,low.2,hi,ge,we,cn]
  have low:12*v-10*i+2*b≤(5*y-6*a-18*i+24*v+6*b-3*e)/3 ∧
       9*v-8*i+6*b≤(5*y-6*a-18*i+24*v+6*b+15*e)/3 := by
    clear * - hy hz py an av ii bi bn vn iv en eu src
    clear_value y
    by_cases vv:v=1
    · have :=av vv;omega
    by_cases ie:i=1
    · by_cases bb:b=1 <;> omega
    by_cases aa:a=0 <;> by_cases ey:e=1 <;> omega
  have h1:3*(12*v-10*i+2*b)≤5*y-6*a-18*i+24*v+6*b-3*e := by clear * - low;omega
  have h2:3*(9*v-8*i+6*b)≤5*y-6*a-18*i+24*v+6*b+15*e := by clear * - low;omega
  unfold y at h1 h2
  constructor <;> linarith only [h1,h2,we,so,gc]

end AstraLog6430
