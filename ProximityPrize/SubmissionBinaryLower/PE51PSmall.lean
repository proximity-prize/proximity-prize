import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

theorem Point39.pePricep32 : ValidP50 32 pSpec45 ⟨45,60,16,46,72,18,4,0,0,0,14,142,-57,115,1⟩ 2 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct|ct,y1⟩
    · linarith only [hc,hi,vn,hs,b0,re,qn,vrw,ct,l1,y1]
    · linarith only [lo,hc,hL,en,vn,hr,hs,b0,qn,qh,vrw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [hc,hL,hi,vn,hK,b0,qn,ct,y1,zk,zw]
    · linarith only [lo,hc,hL,eu,vn,hK,hs,b0,qn,qh,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [hc,hL,en,hi,vn,ha,hs,b0,so,hG,fy,alt,cond]
      · linarith only [hc,hL,en,hi,hr,hs,b0,so,hG,fy,alt,cond]
      · linarith only [hc,hL,en,hi,vn,ha,hs,b0,so,hG,dt,fy,cond]
      · linarith only [hc,hL,en,hi,hr,hs,b0,so,va,hG,fy,alt,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,en,hi,hr,hs,b0,so,hG,dt,fy,alt]
    · linarith only [hc,en,hi,hr,hs,b0,so,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,en,hi,hr,hs,b0,so,hG,fy,alt,arg]
    · linarith only [hc,hL,en,hi,vn,ha,hs,b0,so,hG,fy,alt,arg]
    · linarith only [hc,en,hi,hs,b0,hw,residual,rG,reH,fy,arg,argL]
    · linarith only [hc,hL,en,hi,hs,b0,hG,hw,residual,rG,fy,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have reV : e+2*v ≤ r := by clear * - hr en eu hi vn iv hp hv3; by_cases vv : v=1 <;> omega
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hi,vn,ha,hs,b0,so,ww,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,reV,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,ww,ge,mb,mt,nl,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,reV,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,ww,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,vn,hs,b0,so,ke,me,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hi,hr,ha,hs,b0,va,ww,me,ge,mb,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,reV,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,ww,l0,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,ha,hs,b0,ke,ww,l0,me,ge,mb,ny]
      · linarith only [hc,en,hi,hs,b0,so,ke,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,hs,b0,ke,reV,me,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,hL,en,hi,hr,ha,hs,b0,ke,ww,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,en,hi,hr,ha,hs,b0,ke,ww,ge,gc,mb,ny]
      · linarith only [hL,en,hi,hr,hs,b0,ke,reV,me,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hi,hr,hs,b0,ke,reV,ge,gc,mb,ny,mL]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 32 ≤ H := by omega
    have up : H ≤ 32 := by omega
    have va : v ≤ a := by clear * - vn iv hi ha hv1; by_cases vv : v=1 <;> omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,pSpec45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,en,ha,hs,b0,so,va,qn,qh,geq,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,en,ha,hs,b0,so,va,qn,qh,geq,ge,arg,ny]
      · linarith only [lo,hc,en,ha,hs,b0,va,qn,qh,geq,k2,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-90 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,ha,b0,so,up,qn,geq,k4,ge,arg,ny,mc6]
      · linarith only [hc,en,hi,vn,ha,hs,b0,so,qn,geq,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-72 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,b0,so,up,qn,geq,k4,ge,arg,ny,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-2*v-43 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r-e-a+3*i-2*v-65 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,en,vn,b0,up,ie,qh,geq,k3,ge,arg,ny,nl,mc1,mc4]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · linarith only [lo,hc,hL,en,ha,hs,b0,so,qn,qh,geq,k2,ge,arg,ny]
        · linarith only [lo,hc,hL,en,ha,hs,b0,so,qn,qh,geq,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      linarith only [lo,hL,en,hr,ha,hs,b0,va,qn,qh,geq,k2,ny,gc,gc2]

theorem Point39.pePricep64C : ValidP50 64 pSpec45 ⟨23,56,5,42,0,18,3,0,0,0,0,183,-28,1,1⟩ 5 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct|ct,y1⟩
    · linarith only [hc,hi,vn,hr,hs,b0,qn,vw,l1,y1]
    · linarith only [lo,hc,hL,en,vn,iv,hr,b0,qn,qh,vrw,ct,y1]
    · linarith only [hc,hL,hi,vn,hK,b0,qn,vw,ct,y1]
    · linarith only [lo,hc,hL,vn,hK,hs,b0,qn,qh,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [hc,hL,en,hi,hr,ha,hs,b0,hG,fy,alt,cond]
      · linarith only [hc,hL,en,hi,hr,hs,b0,hG,fy,alt,cond]
      · linarith only [hc,hL,en,hi,hr,ha,hs,b0,hG,fy,alt,cond]
      · linarith only [hc,hL,en,hi,hr,hs,b0,hG,dt,fy,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [hc,hL,en,hi,hr,hs,b0,hG,dt,fy,alt]
    · linarith only [hc,en,hi,hr,hs,b0,hG,fy,alt,arg,argL]
    · linarith only [hc,hL,en,hi,hr,hs,b0,hG,fy,alt,arg]
    · linarith only [hc,hL,en,hi,vn,ha,hs,b0,so,hG,fy,alt,arg]
    · linarith only [hc,en,hi,ha,hs,b0,rG,reH,fy,alt,arg,argL]
    · linarith only [hc,hL,en,hi,hs,b0,hw,rG,reH,fy,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,me,ge,mb,mt,ny]
      · linarith only [hc,en,hi,vn,hs,b0,so,ke,me,ge,mb,mt,ny]
      · linarith only [hc,hL,en,hi,hr,ha,hs,b0,ke,me,ge,mb,ny]
      · linarith only [hc,en,hi,hr,hs,b0,ke,ge,nl,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,l0,ge,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,ha,hs,b0,ke,l0,me,ge,mb,ny]
      · linarith only [hc,en,hi,hs,b0,ke,me,ge,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,en,hi,hr,hs,b0,ke,me,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [hc,en,hi,hr,ha,hs,b0,ke,l0,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [hc,hL,en,hi,hr,ha,hs,b0,ke,ge,gc,mb,ny]
      · linarith only [hL,en,hi,hr,hs,b0,ke,me,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [en,hi,hr,hs,b0,ke,ge,gc,mb,ny,mL]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,pSpec45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny,nl]
      · linarith only [lo,hc,hL,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny]
      · linarith only [lo,hc,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc5 : 0 ≤ 4*r-2*e-a+6*i-5*b-v-232 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,en,hi,vn,ha,b0,so,up,qn,geq,ge,arg,ny,mc5]
      · linarith only [lo,hc,en,vn,ha,hs,b0,so,qn,qh,geq,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r+3*e-6*v-138 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hi,vn,ha,b0,up,qn,geq,k4,ge,arg,ny,mc6]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc5 : 0 ≤ 4*r+2*e-a+i-7*v-174 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,eu,vn,iv,b0,up,qh,geq,ge,arg,ny,nl,mc1,mc5]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · linarith only [lo,hc,hL,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny]
        · linarith only [lo,hc,hL,en,ha,hs,b0,qn,qh,geq,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      linarith only [lo,hL,en,hr,ha,hs,b0,qn,qh,geq,k2,ny,gc,gc2]

theorem Point39.pePricep64L : ValidP50 64 pSpec45 ⟨180,284,56,209,459,90,14,1,0,0,0,789,75,0,5⟩ 11 := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    obtain ⟨vre,vrw,vk,_⟩ := numZero50 q hw gap hn hv3
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have vw : v-i ≤ K+w := by clear * - hi vn iv hv3 hn vk; by_cases vv:v=1 <;> by_cases neg:w<0 <;> omega
    rcases cost with ⟨ct,l1,x1,y1⟩|⟨ct,y1⟩|⟨ct|ct,y1⟩
    · linarith only [hc,hi,vn,hs,bi,re,qn,vrw,ct,l1,x1,y1]
    · linarith only [lo,hc,hL,hX,hi,vn,hr,hs,bi,re,qh,vrw,ct,y1]
    · have zk : e+2*v ≤ K+i := by
        clear * - en eu hp hi vn iv vk so hn src hv3 mod16 ct b0
        by_cases iz : i=1 <;> by_cases vv : v=1 <;> by_cases neg : w<0 <;> omega
      have zw : e ≤ K+w+i := by clear * - en eu hp hi vw mod16 ct src lo hr vn iv; omega
      linarith only [hc,hL,hX,hi,vn,hK,bi,qn,ct,y1,zk,zw]
    · linarith only [lo,hc,hL,hX,eu,vn,hK,hs,bi,qn,qh,vw,ct,y1]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    obtain ⟨va,residual,rG,reH⟩ := numFar50 q b0 bi so evenH hG hw hcase
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    rcases hY with ⟨dt,fy⟩|⟨dt,fy⟩
    · have neg : K-r+w < 0 := by omega
      rcases hcase with alt|alt <;> rcases hfar neg with cond|cond
      · linarith only [lo,hc,hL,hX,eu,hi,vn,ha,hs,bi,so,hG,fy,alt,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,bi,re,hG,reH,fy,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,vn,ha,hs,bi,so,hG,dt,fy,cond]
      · linarith only [lo,hc,hL,hX,eu,hi,hs,bi,re,hG,reH,fy,cond]
    rcases hcase with alt|alt <;> rcases parity with arg|⟨arg,argL⟩|arg
    · linarith only [lo,hc,hL,hX,eu,hi,hs,bi,re,reH,dt,fy,alt]
    · linarith only [lo,hc,hX,eu,hi,hs,bi,re,reH,fy,alt,arg,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,hs,bi,re,reH,fy,alt,arg]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,ha,hs,bi,residual,reH,fy,alt,arg]
    · linarith only [lo,hc,hX,eu,hi,vn,ha,hs,bi,residual,rG,reH,fy,alt,argL]
    · linarith only [lo,hc,hL,hX,eu,hi,vn,hs,bi,residual,rG,reH,fy,arg]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG ke ww hv3 l0 x0 hN
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have nk : e+2*v ≤ K+i := by clear * - hr en eu hi vn iv hp hv3 so ke b0; by_cases vv : v=1 <;> omega
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hm,me,mx,large,rest,near⟩ := hN
    rcases hG with ge|⟨ge,gc⟩|⟨ge,gc⟩
    · rcases near ge with ⟨mt,ny⟩|⟨mt,nl,nx,ny⟩|⟨mt,nl,nx,ny⟩|⟨nl,nx,ny⟩ <;> rcases hm with mb|mb
      · linarith only [lo,hc,eu,hi,vn,ha,hs,bi,ke,ww,me,mx,ge,mb,mt,ny]
      · have nex : 3*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,bi,re,ke,me,mx,mb,mt,ny,nex]
      · linarith only [lo,hc,eu,hi,ha,hs,bi,re,ke,mx,ge,mb,mt,nl,ny]
      · have nex : 2*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,hs,bi,re,ke,mx,mb,mt,nl,ny,nex]
      · linarith only [lo,hc,eu,hi,ha,hs,bi,re,ke,me,mx,ge,mb,mt,ny]
      · have nex : 1*H+2*e ≤ 2*r+4*i := by
          obtain ⟨d,hd⟩ := hv3.1
          clear * - en eu hp hi vn iv ge mb mt hd
          by_cases iz : i=1 <;> omega
        linarith only [lo,hc,eu,hi,vn,b0,so,ke,me,mx,ge,mb,mt,ny,nex]
      · linarith only [lo,hc,hL,eu,hi,ha,hs,bi,re,ke,me,mx,ge,mb,ny]
      · linarith only [hc,hi,vn,bi,re,ke,ww,ge,nl,nx,ny,nk]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,ha,hs,bi,re,ke,l0,x0,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,ha,hs,bi,re,x0,ge,gc,mb,ny,mL,mG]
      · linarith only [lo,hc,eu,hi,hs,bi,re,ke,me,mx,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,hc,eu,hi,hs,bi,re,ke,me,mx,ge,gc,mb,ny]
    · have ny := rest (by omega)
      rcases hm with mb|mb <;> rcases le_or_gt M (4*G-H) with mG|mG
      · linarith only [lo,hc,eu,hi,ha,hs,bi,re,ke,l0,x0,ge,gc,mb,ny]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,ha,hs,bi,re,l0,x0,ge,gc,mb,ny,mL,mG]
      · linarith only [lo,eu,hi,hs,bi,re,ke,l0,me,mx,gc,mb,ny,mG]
      · obtain ⟨mL,mG⟩ := large mG
        linarith only [lo,eu,hi,vn,bi,so,re,ww,mx,ge,gc,ny,nk,mL,mG]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw geq h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    obtain ⟨_,k1,k2,_,k3,k4,vK,_,_,ie⟩ := numMain50 q b0 bi so src sv geq h2r h5 _ _ rfl rfl
    rcases q with ⟨_,hc,hL,hX,⟨en,eu⟩,hi,⟨vn,iv⟩,hr,ha,hK,hs,hv1,_,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    have lo : 64 ≤ H := by omega
    have up : H ≤ 64 := by omega
    have re : e ≤ r := by clear * - en eu hr hp; omega
    have wr : r+1 ≤ w := by omega
    rcases hmc with ge|⟨ge,gc⟩|⟨ge,gc⟩|⟨ge,gc,gc2⟩
    · have mh := ht ge
      simp only [Main,pSpec45] at mh
      rcases mh with ⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny⟩|⟨arg,ny⟩|⟨arg,nl,nx,ny⟩|⟨arg,nx,ny⟩|⟨arg,nl,ny,_⟩|⟨arg,ny⟩
      · linarith only [lo,hc,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny,nx]
      · linarith only [lo,hc,hX,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny,nl]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc6 : 0 ≤ 3*r-3*e+6*i-6*b-174 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hL,hX,eu,hi,vn,ha,b0,up,qn,geq,k4,ge,arg,ny,mc6]
      · linarith only [lo,hc,eu,vn,ha,hs,b0,qn,qh,geq,k4,ge,arg,ny,nl,nx]
      · linarith only [lo,hc,hL,eu,hi,vn,ha,b0,qn,geq,k2,k4,ge,arg,ny,nx]
      · have choices := numOpt50 ⟨en,eu⟩ hi ⟨vn,iv⟩ b0 bi ie vK
        have mc1 : 0 ≤ 2*r-a+i-3*v-86 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        have mc4 : 0 ≤ 3*r+e-a+i-5*v-130 := by
          clear * - choices up lo so wr geq k1 k2 hp ha ge arg
          rcases choices with a0|a0|a0|a0|a0 <;> omega
        linarith only [hc,hX,eu,hi,vn,bi,up,qh,geq,k3,ge,arg,ny,nl,mc1,mc4]
      · rcases h7 ge arg with ⟨arg,ny⟩|arg
        · linarith only [lo,hc,hL,hX,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny]
        · linarith only [lo,hc,hL,hX,eu,ha,hs,bi,qn,qh,geq,k2,ge,arg,ny]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt2 ge with arg|⟨arg,nl⟩|arg
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,k2,ny,gc,arg,nl]
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      rcases hmt3 ge with ⟨_,arg|arg⟩|⟨arg,nl,nx⟩|arg
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,ge,gc]
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,gc,arg]
      · linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,gc,arg]
    · have ny := hmt (by omega)
      simp only [pSpec45] at ny
      linarith only [lo,hL,hX,eu,ha,hs,bi,re,qn,qh,geq,k2,ny,gc,gc2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
