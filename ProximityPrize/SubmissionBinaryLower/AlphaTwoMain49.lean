import ProximityPrize.SubmissionBinaryLower.AlphaTwoBase49
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6300
theorem two49_main (t:ℤ) : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
    r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤ G → twoSpec.rest*H≤ yT) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ xT) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main twoSpec H (K-r+w) L xT yT) →
    0≤ two49.localPrice K r w G e c L xT yT z v i b e := by
  intro K r w G e v i a H c L xx yy b z q range b0 bi so src ve hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Weight.localPrice,two49,zero_mul,add_zero,zero_add,sub_zero]
  clear range
  simp only [Main,twoSpec] at hmt ht

  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hs0 : 0 ≤ s := by unfold s; linarith only [so]
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
  have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
  have hy3 : 3*(a-i)+e ≤ 2*y := by
    clear * - py hy hy' ha hi hv he src
    clear_value y
    by_cases h : i=1
    · have := src h
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := by omega
      rcases av with av|av|av|av|av <;> omega
    have iz : i=0 := by omega
    omega
  have ext : e+b ≤ s+a+i := by
    have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    clear * - par hs0 ha hi hv he b0 bi
    clear_value s
    omega
  have va : v=1 → a=1 := fun h => (hv1 h).1
  have cutU : H ≤ 10*y-18*a-6*s+18*i-24*v-6*b → 0 ≤ 32187*a+5341*y+50187*s+237915*i+23844*v-143763*b-56124*e := by
    intro tight
    clear * - hy hy3 hy' py ha hi hv he b0 bi src va hs0 ext tight hH
    clear_value s y
    by_cases v1 : v=1
    · have h:=va v1
      linarith only [h,hy,hi,hv.2,v1,b0,bi,hs0,he.2]
    have vz : v=0 := by omega
    by_cases i1 : i=1
    · linarith only [vz,hy,hi,i1,bi,hs0,ha,he.2]
    have iz : i=0 := by omega
    by_cases ez:e=0
    · linarith only [ez,hy,ha,hs0,iz,vz,bi]
    have ep:e=1:=by omega
    by_cases az:a=0
    · have sy : 1≤ s ∧ 3≤ y:=by omega
      linarith only [sy,ep,az,vz,iz,bi]
    by_cases ao:a=1
    · have yy:5≤ y:=by omega
      linarith only [yy,ao,ep,vz,iz,bi,hs0]
    have aq:2≤ a:=by omega
    linarith only [aq,ep,iz,vz,hs0,hy,bi]
  have cutW : 0 ≤ -116493*a+87941*y+627*s+386595*i-174396*v-193323*b-56124*e ∧ 0 ≤ -37113*a+43841*y+27087*s+307215*i-68556*v-166863*b-56124*e := by
    clear * - hy hy3 hy' py ha hi hv he b0 bi src va hs0 ext
    clear_value y s
    by_cases v1 : v=1
    · have h:=va v1
      constructor <;> linarith only [h,hy,hi,hv.2,v1,b0,bi,hs0,he.2]
    have vz : v=0 := by omega
    by_cases i1 : i=1
    · have se:=src i1
      constructor <;> linarith only [vz,hy3,hi,i1,bi,hs0,ha,se]
    have iz : i=0 := by omega
    by_cases az : a=0
    · have hye:e≤ y:=by omega
      constructor <;> linarith only [hye,az,vz,iz,hs0,ext,bi,b0,he.1]
    by_cases ez:e=0
    · constructor <;> linarith only [ez,hy3,ha,hs0,iz,vz,bi]
    have ep:e=1:=by omega
    by_cases ao:a=1
    · have yy:3≤ y:=by omega
      constructor <;> linarith only [yy,ao,ep,vz,iz,bi,hs0]
    have aq:2≤ a:=by omega
    constructor <;> linarith only [aq,ep,iz,vz,hs0,hy',bi]
  unfold s y at cutU cutW
  rcases hmc with h|h|h|h
  · obtain u|u|u|u|u|u|u|u :=ht h
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · have r:=cutU (by linarith only [h,hwr,u,hH])
      linarith only [r,hwr,h,u,hH,hL,hX,hc,hz]
    · simp at u
    · linarith only [cutW.1,hwr,h,u,hH,hL,hX,hc,hz]
  all_goals have m:=hmt (by linarith only [h.1,hH])
  all_goals linarith only [cutW.2,hwr,h.1,h.2,hH,hL,hX,hc,hz,m]

theorem validTwo49 (t:ℤ):Valid43 t twoSpec two49 :=
  ⟨two49_zero t,two49_far t,two49_near t,two49_main t⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
