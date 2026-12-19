import ProximityPrize.SubmissionBinaryLower.Fork53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA32_0x53:Rules53 .a 32 ⟨2136755220,1143067629,-1230148563,461215011,561717219,-931960102,-113771432,0,293679955,1571567836,5225622,291279358,-494547311,140966529,35532879,0,23494397⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,ezr,erz,kwz,t,l,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,ay,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases h.noGPay with s2|⟨s2,s21⟩|s2
          · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s2]
          · linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,t,y,s2]
          · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,erz,ar,t,y,s01,s1,s2]
      · linarith only [lev,h.bi,re,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,t,y,s0]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pole.1,ut,h.q.hc,rb,h.cz,h.q.hL,erz,az,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s1]
    · linarith only [lev,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.q.hL,ezr,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.cz,h.q.hL,ezr,erz,kwz,t,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
      · rcases h.fix with s1|⟨s1,s11,s12⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s0,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0,s01,s11]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kwz,t,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,ezr,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,h.cz,h.q.hL,hg,ie,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,t,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,j,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,ur,h.q.hc,cm,rb,h.cz,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,cm,rb,h.cz,ie,hk,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,rb,h.cz,rv,hL,lmu,g,y,s0,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,rb,h.cz,hk,rv,y,s0,s1,s2,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,cm,rb,h.cz,rv,lmu,y,s0,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,ut,uk,ur,h.q.hc,h.cz,hg,high.eq,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,ur,h.q.hc,cm,h.cz,high.eq,lm,la,lb,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2,s3]
              · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s2,s3,s4]
                · have s46:1≤e:=by have:=h.q.hi;omega
                  linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s2,s3,s41]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2,s3]
              · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s2,s3,s4]
                · have s46:1≤e:=by have:=h.q.hi;omega
                  linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s01,s2,s3,s41]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,la,y,t,s0,s01,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,y,t,s0,s12]
        · rcases step53 e 0 with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s2]
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1,s2]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,high.w2,la,y,t,s1,s2,s3]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,high.w2,la,y,t,s1,s2,s31]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases step53 p (79) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,ay,cm,h.cz,high.eq,g,y,t,l,s01,s1,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,ay,cm,h.cz,high.eq,lm,g,y,t,l,s1,s2,s3,s4]
              · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ya,h.q.hc,cm,h.cz,ie,high.w5,lm,y,t,l,s01,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,cm,h.cz,ie,high.eq,high.w2,high.w5,g,y,t,l,s01,s4]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s11,s16]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,ie,high.w2,high.w5,lm,y,t,l,s01,s2]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases step53 p (79) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,ay,cm,h.cz,high.eq,g,y,t,l,s01,s1,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,ay,cm,h.cz,high.eq,lm,g,y,t,l,s1,s2,s3,s4]
              · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                · linarith only [lev,h.bi,h.pay.pole.1,ut,ya,h.q.hc,cm,h.cz,ie,high.eq,high.w5,lm,y,t,l,s01,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s01,s4]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s11,s16]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s1,s11,s16]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateA32_1x53:Rules53 .a 32 ⟨1759460682,1309799127,-1234489832,493593558,532983395,-987363403,-123651583,0,233330001,0,5228584,199437623,-447274123,114640687,28366788,16409673,19106757⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,ezr,erz,kwz,t,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s01]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · rcases step53 e 0 with s2|s2
          · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1,s2]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s01]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,h.q.hX,erz,az,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,t,y]
    · rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,t,x,y,s0]
      · rcases h.z54 with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,uv,av,uk,ue,h.q.hc,h.cz,h.q.hL,kwz,x,y,s0,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.q.hL,h.q.hX,ez,ezr,kwz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ef,her,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,t,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,hX,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,xmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
            · rcases h.fix with s3|⟨s3,s31,s32⟩
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,cm,h.cz,hs,l,x,y,g,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,un,ue,cm,rb,h.cz,l,x,y,g,s2,s3,s32]
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
            · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,ya,cm,h.pay.floor,h.cz,hk,hs,l,x,y,g,s1,s2]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,hk,rv,l,x,y,g,s07,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,l,x,y,g,s01,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,cm,h.pay.floor,h.cz,hs,hL,hX,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,rb,h.cz,hk,lmu,xmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,xmu,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hX,xmu,g,y,s0,s1,s21]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s4|s4
              · rcases step53 w (0) with s5|s5
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,h.cz,hk,xmu,y,s1,s11,s2,s21,s3,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.cz,hs,xmu,y,s0,s1,s11,s2,s21,s3,s5]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ue,ya,h.pay.floor,h.cz,hk,xmu,y,s0,s1,s11,s2,s21,s3,s4]
            · have s36:1≤e:=by have:=h.q.hi;omega
              have s37:=hv s3
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.cz,hk,rv,xmu,y,s1,s11,s2,s21,s37]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hX,xmu,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,y,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
          · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
          · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
          · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,g,y,t,l,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,hw,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,lb,cg,y]

theorem rateE32_0x53:EvenRules53 32 ⟨3505529766,1868158366,-1776406837,894977154,582737824,-271561637,-856412095,48209867,235109512,76740955,5329838,23818326,150,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,erz,t]
    · linarith only [lev,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,erz,az,ar,t]
    · linarith only [lev,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,erz,az,ar,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,hw,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,hw,s0]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases h.bucket hg with s0|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
    · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s2|s2
        · rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,la,s2,s3]
          · rcases step53 a (0) with s4|s4
            · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,ay,h.q.hc,high.w5,la,s11,s3,s5]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,high.eq,s0,s3,s4,s5]
            · rcases step53 e 0 with s5|s5
              · rcases splitGap53 h.q.hp (by decide) (13) with s6|s6
                · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,ie,high.eq,s2,s4,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ay,h.q.hc,cm,high.eq,s2,s6]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,s0,s2,s3,s5,s6]
                · rcases step53 a (2) with s7|s7
                  · rcases h.vCases with s8|⟨s8,s81,s82,s83,s84,s85⟩
                    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s9|s9
                      · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,s11,s3,s6,s9]
                      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,s0,s3,s5,s6,s7,s8,s9]
                    · have s86:1≤e:=by have:=h.q.hi;omega
                      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,s2,s3,s5,s6,s83]
                  · rcases splitGap53 h.q.hp (by decide) (13) with s8|s8
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,s2,s6,s7,s8]
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s2,s5,s6,s8]
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,lm,s0,s11,s2,s3,s4,s5]
              · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s4,s5]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s4,s5]
              · rcases splitGap53 h.q.hp (by decide) (12) with s6|s6
                · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s5,s6]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,high.w2,high.w5,s0,s11,s2,s3,s31,s36]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s2|s2
        · rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,la,s2,s3]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
            · rcases step53 a (0) with s5|s5
              · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,s11,s3,s6]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,high.eq,s0,s3,s5,s6]
              · rcases step53 e 0 with s6|s6
                · rcases splitGap53 h.q.hp (by decide) (13) with s7|s7
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,ie,high.eq,s2,s5,s6,s7]
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ay,h.q.hc,cm,high.eq,s2,s7]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,s0,s2,s3,s4,s6]
            · rcases step53 e 0 with s5|s5
              · rcases splitGap53 h.q.hp (by decide) (13) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,h.q.hc,hg,high.eq,s2,s4,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s2,s4,s6]
              · rcases step53 a (2) with s6|s6
                · rcases h.vCases with s7|⟨s7,s71,s72,s73,s74,s75⟩
                  · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s8|s8
                    · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,s11,s3,s8]
                    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,s0,s3,s4,s5,s6,s7,s8]
                  · have s76:1≤e:=by have:=h.q.hi;omega
                    linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,s2,s3,s4,s5,s73]
                · rcases splitGap53 h.q.hp (by decide) (13) with s7|s7
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,s2,s4,s6,s7]
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s2,s4,s5,s7]
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · rcases step53 e 0 with s4|s4
            · rcases splitGap53 h.q.hp (by decide) (11) with s5|s5
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,lm,s0,s11,s2,s3,s5,s6]
                · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.w5,lm,s0,s11,s2,s3,s4,s5,s6]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s5,s6]
                · rcases splitGap53 h.q.hp (by decide) (12) with s7|s7
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s6,s7]
                  · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
                    · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s7,s8]
                    · rcases step53 a (8) with s9|s9
                      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s7,s8,s9]
                      · rcases splitGap53 h.q.hp (by decide) (13) with s10|s10
                        · linarith only [lev,h.bi,h.pay.pole.1,un,cm,h.pay.floor,ie,high.eq,high.w5,s0,s2,s3,s4,s8,s9,s10]
                        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s2,s3,s8,s10]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s5|s5
              · rcases step53 i 0 with s6|s6
                · rcases step53 p (39) with s7|s7
                  · linarith only [lev,h.bi,h.pay.pole.1,un,yn,ay,cm,high.w5,lm,s0,s11,s2,s3,s4,s6,s7]
                  · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,high.w5,lm,s0,s11,s2,s3,s4,s7]
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,high.w5,lm,s0,s2,s3,s4,s5,s6]
              · rcases step53 i 0 with s6|s6
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,high.w5,lm,s0,s11,s2,s3,s4,s5,s6]
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,high.w2,high.w5,lm,s0,s2,s3,s4,s5,s6]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,high.eq,high.w2,high.w5,s0,s11,s2,s3,s31,s36]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s2|s2
        · rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,un,ay,h.q.hc,hg,high.eq,la,s1,s2,s3]
          · rcases splitGap53 h.modT (by decide) (0) with s4|s4
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,av,ay,h.q.hc,hg,high.eq,s1,s2,s3,s4]
            · rcases step53 a (0) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,un,yn,cm,high.eq,s0,s2,s3,s4,s5]
              · rcases step53 e 0 with s6|s6
                · rcases splitGap53 h.q.hp (by decide) (13) with s7|s7
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,un,yn,h.q.hc,hg,high.eq,s2,s4,s5,s6,s7]
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,un,yn,ay,h.q.hc,high.eq,s1,s2,s7]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,un,ay,h.q.hc,cm,high.eq,la,s2,s3,s4,s6]
        · rcases h.fix with s3|⟨s3,s31,s32⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,cm,high.w2,high.w5,s0,s1,s2,s3]
          · linarith only [lev,h.q.hi,h.bi,h.pay.pos,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s11,s2,s31]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s2|s2
        · rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,la,s2,s3]
          · rcases step53 a (0) with s4|s4
            · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,s11,s3,s5]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,high.eq,s0,s3,s4,s5]
            · rcases step53 e 0 with s5|s5
              · rcases splitGap53 h.q.hp (by decide) (13) with s6|s6
                · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,ie,high.eq,s2,s4,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,ay,h.q.hc,cm,high.eq,s2,s6]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,s0,s2,s3,s5,s6]
                · rcases step53 a (2) with s7|s7
                  · rcases h.vCases with s8|⟨s8,s81,s82,s83,s84,s85⟩
                    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s9|s9
                      · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.w5,lm,la,s11,s3,s9]
                      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,s0,s3,s5,s6,s7,s8,s9]
                    · have s86:1≤e:=by have:=h.q.hi;omega
                      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,lm,la,s2,s3,s5,s6,s83]
                  · rcases splitGap53 h.q.hp (by decide) (13) with s8|s8
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,s2,s6,s7,s8]
                    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s2,s5,s6,s8]
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · rcases h.direct hg with s4|⟨s4,s41⟩|s4|s4|s4
            · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,high.w5,lm,la,lb,s2,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,cm,high.w2,high.w5,s0,s1,s2,s4]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s5|s5
              · rcases step53 i 0 with s6|s6
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,yn,cm,high.eq,high.w5,lm,s0,s11,s2,s3,s4,s6]
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,high.w5,lm,s0,s2,s3,s4,s5,s6]
              · rcases step53 i 0 with s6|s6
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,high.w5,lm,s0,s11,s2,s3,s4,s5,s6]
                · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,high.w2,high.w5,lm,s0,s2,s3,s4,s5,s6]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s5|s5
              · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s2,s3,s4,s5]
              · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s5]
            · rcases step53 e 0 with s5|s5
              · linarith only [lev,h.bi,h.pay.pole.1,un,yn,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s4,s5]
              · rcases step53 i 0 with s6|s6
                · linarith only [lev,h.bi,h.pay.pole.1,un,yn,cm,high.eq,high.w5,lm,s0,s11,s2,s3,s4,s5,s6]
                · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s7|s7
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,high.eq,high.w5,lm,s0,s2,s3,s4,s5,s6,s7]
                  · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ya,cm,high.w2,high.w5,lm,s0,s2,s3,s5,s6,s7]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,high.w2,high.w5,s0,s2,s3,s31,s36]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pole.1,un,yn,h.q.hc,hg,high.w5,lm,la,lb,s01]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w5,lm,la,s0,s01]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,high.w5,lm,la,lb,s01]

theorem rateF32_0x53:Rules53 .f 32 ⟨2056287017,1020412571,-1155744724,381821927,579146208,-781455705,-181300702,0,152333158,1367008554,5256341,100889678,-388204982,5095393,33579135,0,8462954⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,ay,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases h.noGPay with s2|⟨s2,s21⟩|s2
          · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s2]
          · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s2,s21]
          · linarith only [lev,h.bi,h.pay.pole.1,ut,ur,ue,ya,h.q.hc,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1,s2]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s1]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
      · rcases h.fix with s1|⟨s1,s11,s12⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s0,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s0,s01,s11]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s1]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.cz,h.q.hL,hg,gr,lf,y,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,ie,gr,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,hg,gr,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,lf,a1,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,uk,h.q.hc,rb,h.cz,hg,hk,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,ie,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uk,ur,cm,rb,h.cz,hs,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,rb,h.cz,rv,hL,lmu,g,y,s0,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,rb,h.cz,rv,y,s0,s1,s2,s21]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,cm,rb,h.cz,hs,rv,lmu,y,s0,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ur,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,h.cz,hg,high.eq,high.w2,lm,la,y,t,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s2,s3]
              · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2,s3,s4]
                · have s46:1≤e:=by have:=h.q.hi;omega
                  linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s2,s3,s43]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
        · rcases step53 e 0 with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s2]
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s1,s2,s3]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2,s33]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
            · rcases step53 e 0 with s3|s3
              · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s0,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2]
          · rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s12,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s0,s12,s2]
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s2]
            · rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s2,s3]
              · rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
                · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2,s3,s4]
                · have s46:1≤e:=by have:=h.q.hi;omega
                  linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s2,s3,s43]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,ie,high.w2,high.w5,lm,y,t,l,s01,s2]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,ie,high.eq,lm,g,y,t,l,s0,s01,s2,s3]
              · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                · linarith only [lev,h.bi,ut,ya,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,ie,high.w2,high.w5,g,y,t,l,s0,s01,s4]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s11,s16]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,ie,high.w2,high.w5,lm,y,t,l,s01,s2]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,ie,high.eq,lm,g,y,t,l,s0,s01,s2,s3]
              · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                · linarith only [lev,h.bi,ut,ya,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s4]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s15,s16]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s1,s11,s15,s16]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,ur,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateF32_1x53:Rules53 .f 32 ⟨1642166978,1254556343,-1183645439,379841236,604354199,-984195135,-167547406,0,166614342,0,5217667,101994597,-379192954,150,26459504,0,9111837⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ue,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,ay,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases h.noGPay with s2|⟨s2,s21⟩|s2
          · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s2]
          · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s2,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,erz,ar,t,y,s01,s1,s2]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01,s1]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s0,s01]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0,s01]
      · rcases splitGap53 h.q.hp (by decide) (3) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s1]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,y,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,ef,gr,her,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,a1,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            have s17:=hv s1
            rcases splitGap53 h.q.hp (by decide) (7) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,hk,lmu,t,y,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,cm,h.pay.floor,h.cz,hk,lmu,y,g,s0,s11,s2]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,l,y,g,s0,s2]
            · rcases h.fix with s3|⟨s3,s31,s32⟩
              · rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,y,g,s0,s2,s4]
              · rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ue,cm,h.cz,hs,l,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,ue,cm,h.cz,l,y,g,s0,s2,s3,s32,s42,s43,s44]
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,y,g,s0,s1,s2]
            · rcases h.fix with s3|⟨s3,s31,s32⟩
              · rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,y,g,s0,s1,s2,s4]
              · linarith only [lev,h.bi,h.q.he.2,re,h.so,un,ue,ya,cm,rb,h.cz,hs,hL,l,y,g,s1,s2,s3,s32]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,hk,rv,l,y,g,s07,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,l,y,g,s01,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,rb,h.cz,hk,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,g,y,s0,s1,s21]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s4|s4
              · rcases step53 w (0) with s5|s5
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.cz,hk,y,s1,s11,s2,s21,s3,s5]
                · rcases h.fix with s6|⟨s6,s61,s62⟩
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,h.cz,hs,y,s1,s11,s2,s21,s5,s6]
                  · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ue,h.cz,hs,y,s0,s1,s11,s2,s21,s5,s6,s62]
              · rcases step53 w (0) with s5|s5
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,h.pay.floor,h.cz,hk,y,s1,s11,s2,s21,s3,s4,s5]
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,ya,h.pay.floor,h.cz,hk,hs,y,s1,s11,s2,s21,s4,s5]
            · have s36:1≤e:=by have:=h.q.hi;omega
              have s37:=hv s3
              rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.cz,hk,rv,y,s1,s11,s2,s21,s37,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,hk,rv,y,s1,s11,s2,s21,s31,s4]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hL,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,high.w2,lm,la,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s2,s3]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2,s33,s35]
          · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1]
        · rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1,s23,s25]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s2,s3]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2,s33,s35]
          · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,high.w5,lm,g,y,t,l,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2]
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s15]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,high.eq,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,cg,y]

theorem rateG32_0x53:Rules53 .g 32 ⟨2066322605,1104199703,-1167966742,395937571,575200130,-936279440,-257721643,0,54765053,1738838437,5228845,66798727,-321647845,150,38431236,0,18658117⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,ay,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases h.noGPay with s2|⟨s2,s21⟩|s2
          · linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s2]
          · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s2,s21]
          · linarith only [lev,h.bi,h.q.hv.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,ezr,erz,ar,t,y,s0,s01,s1,s2]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.so,h.pay.pole.1,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,lf,y,s0]
        · rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,av,h.q.hc,h.cz,h.q.hL,gr,t,y,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ef,gr,lf,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,ef,gr,lf,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,hg,ie,hw,ef,gr,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uk,ur,cm,rb,h.cz,h.q.hL,hs,rv,lmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,hg,ie,hs,y,s0]
      · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hs,rv,hL,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,ur,h.q.hc,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (14) with s0|s0
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s22]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
        · rcases step53 e 0 with s1|s1
          · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s0,s1]
          · rcases h.m54 high with ⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s3]
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s4]
                · rcases splitGap53 h.q.hp (by decide) (12) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s1,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s4,s5]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases step53 a (2) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s3]
              · rcases splitGap53 h.q.hp (by decide) (12) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s1,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s11,s3,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
              · rcases splitGap53 h.modT (by decide) (0) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,ie,g,y,t,s0,s1,s2,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,s0,s1,s11,s2,s3]
            · rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
              · rcases step53 e 0 with s4|s4
                · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,s22,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,s0,s1,s22,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s22,s3]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s3]
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s4]
                · rcases splitGap53 h.q.hp (by decide) (12) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s1,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s4,s5]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s2]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases step53 p (79) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,high.eq,g,y,t,l,s0,s01,s1,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,high.eq,lm,g,y,t,l,s0,s1,s2,s3,s4]
              · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                · linarith only [lev,h.bi,ut,ya,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,ie,high.w2,high.w5,g,y,t,l,s0,s01,s4]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s25,s26]
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
              · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s3]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
                · rcases step53 p (79) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,ie,high.eq,g,y,t,l,s0,s01,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,ie,high.eq,lm,g,y,t,l,s0,s3,s4,s5]
                · linarith only [lev,h.bi,ut,ya,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s2,s4]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s25,s26]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1]
        · rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,cm,h.pay.floor,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s01,s1]
        · rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,lm,la,lb,y,t,l,s01,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1,s11]
          · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1]
          · linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,lm,g,y,t,l,s01,s1]
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.bi,h.q.hv.1,h.q.ha,ut,av,cm,h.cz,ie,high.eq,lm,g,y,t,l,s01,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s01,s1]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hL,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s01,s1]
          · rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
            · linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s1]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hL,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s01,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hL,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,cg,y,s02]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,high.eq,high.w2,lm,la,cg,y,s0,s02]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateG32_1x53:Rules53 .g 32 ⟨1896335130,1264223920,-1192548298,402171196,589447338,-978541688,-247053845,0,14019458,0,5230769,68151197,-304234722,150,28517443,2508253,20307390⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · rcases step53 e 0 with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
            · rcases step53 a (2) with s4|s4
              · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s01,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,t,y,s01,s1,s2,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1,s3]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,ef,her,lf,t,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,hX,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
            · rcases h.fix with s3|⟨s3,s31,s32⟩
              · rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,x,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.pay.floor,h.cz,hs,l,x,y,g,s0,s4]
              · rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,cm,h.cz,hk,hs,l,x,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ue,cm,h.cz,hs,l,x,y,g,s0,s32,s40,s42,s44]
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
            · rcases h.fix with s3|⟨s3,s31,s32⟩
              · rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,x,y,g,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,rb,h.cz,hs,l,x,y,g,s0,s1,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,ue,ya,cm,h.pay.floor,rb,h.cz,hs,l,x,y,g,s1,s2,s32]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,hs,l,x,y,g,s07,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hs,rv,l,x,y,g,s01,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,um,ut,uv,uk,ue,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
            · linarith only [lev,h.q.hi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s2]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases h.m54 high with ⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s1,s2,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s1,s2,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s2,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s1,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,x,s1,s2,s3]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
            · rcases step53 i 0 with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4|s4
                · rcases step53 p (39) with s5|s5
                  · linarith only [lev,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s3,s5]
                  · rcases splitGap53 h.q.hp (by decide) (10) with s6|s6
                    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s01,s3,s5,s6]
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,ya,cm,h.cz,h.q.hX,high.w5,lm,la,g,y,t,l,s1,s4]
              · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hX,high.w5,g,y,l,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s01]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2]
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s01,s1]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1,s12]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,cg,y,s01,s1,s2]
          · have s26:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.w2,lm,la,g,cg,y,s1,s2,s23,s25]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (11) with s1|s1
        · rcases top with s2|⟨s2,s22⟩|s2
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s2,s22]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · rcases splitGap53 h.q.hp (by decide) (20) with s4|s4
              · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y,s2,s4]
              · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w5,lm,g,cg,y,s2,s3,s4]
            · have s36:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,g,cg,y,s2,s3,s33,s35]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y]

theorem rateP32_0x53:Rules53 .p 32 ⟨2106543748,1211948398,-1201318179,441852707,557069428,-727276797,-313843597,0,77777168,1321426076,5244412,62198138,-277292548,43469527,19714031,11577314,27284106⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,erz,kwz,t,l,x,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.q.he.1,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,x,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,kz,kwz,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,gr,her,lf,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,gr,her,j,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hX,hg,ie,ef,her,lf,l,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hX,ie,ef,gr,her,l,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,hX,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,ur,cm,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uk,ur,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (14) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (12) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s1,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s0,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,cm,h.cz,high.eq,y,t,l,x,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (12) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s1,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s0,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,cm,h.cz,high.eq,y,t,l,x,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (12) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0,s1]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,high.eq,lm,y,t,l,x,s1,s22]
        · rcases splitGap53 h.q.hp (by decide) (12) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s1]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s1,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s0,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,cm,h.cz,high.eq,y,t,l,x,s1,s2]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3]
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,x,s0,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3]
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,x,s0,s1,s2]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
            · rcases step53 e 0 with s3|s3
              · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s0,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
          · rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s12,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,cm,h.cz,h.q.hL,high.eq,lm,y,t,x,s0,s12,s2]
        · rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 e 0 with s3|s3
              · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s1,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3]
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,x,s0,s1,s2]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
              · linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
                · rcases step53 p (239) with s4|s4
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y7,eq7,s0,s01,s2,s3,s4]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s2,s3,s4]
                · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                  · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w5,lm,g,y7,eq7,s0,s01,s1,s3,s4]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,g,y7,eq7,s0,s01,s4]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,la,g,y7,eq7,s01,s16]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
              · linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
                · rcases step53 p (239) with s4|s4
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y7,eq7,s0,s01,s2,s3,s4]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s2,s3,s4]
                · rcases splitGap53 h.q.hp (by decide) (11) with s4|s4
                  · rcases step53 e 0 with s5|s5
                    · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s01,s1,s3,s4,s5]
                    · linarith only [lev,h.q.hi,h.bi,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s4]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01,s11,s15,s16]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,ur,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y,s01,s1]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,ur,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y,s01,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ur,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.w2,high.w5,lm,la,g,cg,y,s0,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateP32_1x53:Rules53 .p 32 ⟨2094609336,1174282020,-1190909699,437690740,552563159,-990253600,-322480711,0,52861735,0,5243909,45125392,-224041963,20934208,6145642,17139389,27313048⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s01]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01,s1]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · rcases step53 i 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,h.q.hX,ez,erz,kwz,t,qz,y]
    · rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,kwz,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,t,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,uk,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,av,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hX,ef,gr,her,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,rv,hX,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,lmu,xmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,um,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w5,lm,g,y7,eq7,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w5,lm,g,y7,eq7,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]
