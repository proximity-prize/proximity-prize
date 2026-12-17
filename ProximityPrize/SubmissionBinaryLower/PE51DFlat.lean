import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePriced0128G (T : ℤ) (bound : 128 ≤ T) : ValidD50 T 0 (dSpec47 0) ⟨0,314,51,147,0,34,6,13,0,0,0,155,17,0,1⟩ 44 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    norm_num [ZeroED47,oneED47] at cost
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩|⟨ct,x1,y1⟩|⟨ct,y1⟩|⟨ct,y1⟩
    · linarith only [hc,hi,hr,hs,bi,qn,ct,l1,x1,y1]
    · linarith only [lo,hc,hL,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,hX,en,vn,iv,hr,bi,qn,qh,vrw,ct,y1]
    · linarith only [lo,hc,hL,vn,iv,hr,hK,bi,qn,vw,ct,x1,y1]
    · linarith only [hc,hL,hX,vn,hr,hK,hs,bi,qn,vw,ct,y1]
    · linarith only [lo,hc,hL,hX,vn,iv,hr,hK,bi,qn,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [hc,hL,hX,en,hr,ha,hs,bi,hG,reH,fy,alt,cond]
      · linarith only [hc,hL,hX,en,hr,hs,bi,hG,reH,dt,fy,cond]
      · linarith only [hc,hL,hX,en,hr,ha,hs,bi,hG,reH,dt,fy,alt]
      · linarith only [hc,hL,hX,en,hr,hs,bi,hG,reH,dt,fy,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,hX,en,hr,hs,bi,hG,reH,fy,alt,arg]
    · linarith only [hc,hX,en,hr,hs,bi,hG,reH,fy,alt,arg,argL]
    · linarith only [hc,hL,hX,hi,hr,bi,hG,hw,fy,alt]
    · linarith only [hc,hL,hX,en,ha,hs,bi,hG,reH,fy,alt,arg]
    · linarith only [hc,hX,en,hi,hs,bi,hw,rG,reH,fy,arg,argL]
    · linarith only [hc,hL,hX,hi,bi,hG,hw,rG,fy]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have ie : i+v ≤ e := by clear * - vn iv hi en src hv3; by_cases vv : v=1 <;> by_cases iz : i=1 <;> omega
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,vn,hr,ha,hs,bi,re,ie,ke,me,mx,ge,mb,mt,ny]
      · linarith only [hc,vn,hr,hs,bi,re,ie,ke,me,mx,ge,mb,mt,ny]
      · linarith only [hc,hi,hr,ha,hs,bi,ke,me,mx,ge,mb,mt,ny]
      · linarith only [hc,vn,hr,hs,bi,re,ie,ke,mx,ge,mb,mt,nl,ny]
      · linarith only [hc,hL,hX,hi,hr,ha,hs,bi,ke,mx,mb,mt,ny]
      · linarith only [hc,hi,hr,hs,bi,ke,me,mx,ge,mb,mt,ny]
      · linarith only [hc,hX,hi,hr,ha,hs,bi,ke,me,mx,ge,mb,ny]
      · linarith only [hc,hi,hr,hs,bi,ke,ge,nl,nx,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,hX,vn,hr,ha,hs,bi,re,ie,ke,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hi,hr,ha,hs,bi,ke,l0,x0,ge,mb,ny,mG]
      · linarith only [hc,hr,hs,bi,ke,x0,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,hL,hX,vn,iv,hr,ha,hs,bi,ke,ge,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,hi,hr,ha,hs,bi,ke,x0,ge,mb,ny,mG]
      · linarith only [hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hi,hr,hs,bi,ke,x0,me,mx,ge,gc,mb,ny]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    have heq : H=T := by clear * - range bound; unfold Range43 at range; split_ifs at range <;> omega
    have lo : 128 ≤ H := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,dSpec47] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [hc,vn,hr,ha,hs,bi,re,ie,qn,geq,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,vn,iv,ha,hs,bi,re,ie,qn,geq,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,hX,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny]
      · linarith only [lo,hc,vn,iv,ha,hs,b0,so,qn,geq,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,vn,iv,ha,b0,so,qn,geq,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny,nl]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · linarith only [lo,hc,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
        · linarith only [lo,hc,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,vn,iv,ha,hs,bi,ie,qn,k3,k4,ny,ge,gc,arg]
      · linarith only [hX,en,vn,ha,hs,bi,so,ie,qn,k3,ny,ge,gc,arg,nl]
      · linarith only [lo,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [hL,hX,en,vn,ha,hs,bi,so,ie,qn,k3,ny,ge,gc,arg]
      · linarith only [hL,hX,en,vn,ha,b0,so,ie,qn,geq,k3,ny,ge,gc,arg]
      · linarith only [en,vn,ha,hs,bi,ie,qn,geq,k3,ny,ge,gc,arg,nl,nx]
      · linarith only [lo,hL,hX,vn,iv,ha,bi,ie,qn,qh,geq,k3,ny,ge,gc,arg]
    · have ny := hmt (by omega)
      simp only [dSpec47] at ny
      linarith only [hL,hX,en,vn,hr,ha,bi,ie,qn,geq,k3,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
