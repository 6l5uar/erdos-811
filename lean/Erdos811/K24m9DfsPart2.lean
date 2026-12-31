import Erdos811.K24m9DfsCore

/-!
# `K_{10}` Pure-Kernel DFS Refutations (K24m9DfsPart2: reps 8..13)
-/

namespace Erdos811.K24m9DfsCore

private theorem rep8_unsat_priv_s_c4_c3 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629469701256807404668595604435652698121950539973666403890768524812554 660695091124720771201499135 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c4_c5 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629470524009086065271616681920243976799738332542055679483693605527818 660695091125565196137922559 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c4_c7 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471346761364725874637759404835255477526125110444955076618686243082 660695091128942895883616255 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c4_c8 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471758137504056176148298147130894816420021394639592873081226600714 660695091133446495544541183 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c4 : k10Dfs 75 1619958321764540230128651052611053436768280495207647629472169513643386477658836889426534155313917678834230669543766958346 660695091124439296222691327 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c4_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c4_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c4_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c4_c8

private theorem rep8_unsat_priv_s_c6_c3 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629469701256807405416884442749074992242395630649431838629793074716938 660695091124724069748965375 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c6_c5 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629470524009086066019905520233666270920183423217821114222718155432202 660695091125568494685388799 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c6_c7 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471346761364726622926597718257549597971215786210389815643236147466 660695091128946194431082495 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c6_c8 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471758137504056924437136460553188936865112070405027612105776505098 660695091133449794092007423 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c6 : k10Dfs 75 1619958321764540230128651052611053436768280495207647629472169513643387225947675202848828275759008354599665408568316862730 660695091124442594770157567 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c6_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c6_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c6_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c6_c8

private theorem rep8_unsat_priv_s_c7_c3 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629469701256807405791028861905786139302618175987314555999305349669130 660695091124728467812253695 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c7_c5 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629470524009086066394049939390377417980405968555703831592230430384394 660695091125572892748677119 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c7_c8 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471758137504057298581555617264335997087657408287744981618051457290 660695091133454192155295743 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c7 : k10Dfs 75 1619958321764540230128651052611053436768280495207647629472169513643387600092094359559975335981553692482382778080591814922 660695091124446992833445887 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c7_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c7_c5
  | 6, _ => exact Eq.refl true
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c7_c8

private theorem rep8_unsat_priv_s_c8_c3 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629469701256807406165173281062497286362840721325197273368817624621322 660695091124737263938830335 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c8_c5 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629470524009086066768194358547088565040628513893586548961742705336586 660695091125581688875253759 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c8_c7 : k10Dfs 74 1619958321764540230128651052611053436768280495207647629471346761364727371215436031679843718416306461975824554667786051850 660695091128959388620947455 2 6 = true :=
  Eq.refl true

private theorem rep8_unsat_priv_s_c8 : k10Dfs 75 1619958321764540230128651052611053436768280495207647629472169513643387974236513516271122396204099030365100147592866767114 660695091124455788960022527 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c8_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c8_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c8_c7
  | 8, _ => exact Eq.refl true

private theorem rep8_unsat_priv_s : k10Dfs 76 1619958321764540230128651052611053436768280495207647629472169513643388348380932672982269456426644368247817517105141719306 660695091124438196706869247 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep8_unsat_priv_s_c8

private theorem rep8_unsat_priv : k10Dfs 77 1619958321764540230128651052611053436768280495207647629472169513643388348380932672982269456426644368247817517105141719306 660695091124438196706869247 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep8_unsat_priv_s

theorem rep8_unsat : k10Dfs 77 1619958321764540230128651052611053436768280495207647629472169513643388348380932672982269456426644368247817517105141719306 660695091124438196706869247 2 3 = true := rep8_unsat_priv

private theorem rep9_unsat_priv_s_c4_c3 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445482187942952074112925911834085610535078000704053158082228810621194 627135743596255036194160639 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c4_c5 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483010695230734715946989318676889212865793272442433675153891336458 627135743597099461130584063 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c4_c6 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483422071370065017457528060972528551759689556637071471616431694090 627135743598225361045815295 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c4_c8 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445484244823648725620478605545563807229547482125026347064541512409354 627135743604980760537202687 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c4 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788055921989144287859446568441378409220984861004052766986 627135743595973561215352831 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c4_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c4_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c4_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c4_c8

private theorem rep9_unsat_priv_s_c6_c3 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445482187942952074861214750147507904655523091379818592821253360525578 627135743596258334741626879 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c6_c5 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483010695230735464235827632099183333310883948207868414178441240842 627135743597102759678050303 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c6_c8 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445484244823648726368767443858986101349992572800791781803566062313738 627135743604984059084668927 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c6 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788056670277982601281740688886469084986419600028602671370 627135743595976859762819071 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c6_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c6_c5
  | 6, _ => exact Eq.refl true
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c6_c8

private theorem rep9_unsat_priv_s_c7_c3 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445482187942952075235359169304219051715745636717701310190765635477770 627135743596262732804915199 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c7_c5 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483010695230735838380246788810330393533429286090585783690716193034 627135743597107157741338623 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c7_c6 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483422071370066139890785531105969732427325570285223580153256550666 627135743598233057656569855 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c7_c8 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445484244823648726742911863015697248410215118138674499173078337265930 627135743604988457147957247 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c7 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788057044422401757992887749109014422869136969540877623562 627135743595981257826107391 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c7_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c7_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c7_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c7_c8

private theorem rep9_unsat_priv_s_c8_c3 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445482187942952075609503588460930198775968182055584027560277910429962 627135743596271528931491839 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c8_c5 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483010695230736212524665945521477453755974623973303153202991145226 627135743597115953867915263 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c8_c6 : k10Dfs 74 1619958321651810186155677936635231916598174817211717445483422071370066514035204687817116792649870908167940949665531502858 627135743598241853783146495 2 6 = true :=
  Eq.refl true

private theorem rep9_unsat_priv_s_c8 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788057418566820914704034809331559760751854339053152575754 627135743595990053952684031 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c8_c3
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c8_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c8_c6
  | 7, _ => exact Eq.refl true
  | 8, _ => exact Eq.refl true

private theorem rep9_unsat_priv_s : k10Dfs 76 1619958321651810186155677936635231916598174817211717445484656199788057792711240071415181869554105098634571708565427527946 627135743595972461699530751 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep9_unsat_priv_s_c8

private theorem rep9_unsat_priv : k10Dfs 77 1619958321651810186155677936635231916598174817211717445484656199788057792711240071415181869554105098634571708565427527946 627135743595972461699530751 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep9_unsat_priv_s

theorem rep9_unsat : k10Dfs 77 1619958321651810186155677936635231916598174817211717445484656199788057792711240071415181869554105098634571708565427527946 627135743595972461699530751 2 3 = true := rep9_unsat_priv

private theorem rep10_unsat_priv_s_c2_c5 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865650724703589767124634281942186381957433851812263729963787268333834 776761412273972100257021951 2 6 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6_c4_c5 : k10Dfs 72 1619958321839693592777447891696089561133911958853218001205811550579116223369281794831970746984785605459464520101414510858 776761707711233555689373695 2 8 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6_c4_c7 : k10Dfs 72 1619958321839693592777447891696090555780384778426502311970307844220796424281583389527406276949846708631912111480206729482 776762593154949093773017087 2 8 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6_c4 : k10Dfs 73 1619958321839693592777447891696091550426857597999786622734804137862476625193884984222841806914907811804359702858998948106 776761412563328376328159231 2 7 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6_c4_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6_c4_c7
  | 8, _ => exact Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6_c7 : k10Dfs 73 1619958321839693592777447891696091550426857599356725168484603302982449105764446404378349500562611982596764537293484794122 776761414580941009419501567 2 7 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6_c8 : k10Dfs 73 1619958321839693592777447891696091550426857599809038017067869691355773265954633544430185398445180039527566148771646742794 776761416886784018666749951 2 7 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c6 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865651136079729097426144820684482021296327748096458367760249808691466 776761412275098000172253183 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6_c4
  | 5, _ => exact Eq.refl true
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6_c8

private theorem rep10_unsat_priv_s_c2_c8_c4_c5 : k10Dfs 72 1619958321839693592777447891696089561133911958853218001206634302857776826390359279423249424772578173848740113026495226122 776761707717988955180761087 2 8 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c8_c4_c7 : k10Dfs 72 1619958321839693592777447891696090555780384778426502311971130596499457027302660874118684954737639277021187704405287444746 776762593161704493264404479 2 8 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c8_c4 : k10Dfs 73 1619958321839693592777447891696091550426857597999786622735626890141137228214962468814120484702700380193635295784079663370 776761412570083775819546623 2 7 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8_c4_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8_c4_c7
  | 8, _ => exact Eq.refl true

private theorem rep10_unsat_priv_s_c2_c8_c6 : k10Dfs 73 1619958321839693592777447891696091550426857598904412319902159666887785548595336748917792280467836494055238518740403560714 776761413434774904287264767 2 7 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c8_c7 : k10Dfs 73 1619958321839693592777447891696091550426857599356725168485426055261109708785523888969628178350404550986040130218565509386 776761414587696408910888959 2 7 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c2_c8 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865651958832007758029165898169073299974115540664847643353174889406730 776761412281853399663640575 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8_c7
  | 8, _ => exact Eq.refl true

private theorem rep10_unsat_priv_s_c2 : k10Dfs 75 1619958321839693592777447891696091550426857600261350865652370208147088330676436911368939313009436949042281149637429764362 776761412272846200341790719 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2_c8

private theorem rep10_unsat_priv_s_c4 : k10Dfs 75 1619958321839693592777447891696091550426857600261350865652370208147089078965275224791233433454527624807715888661979668746 776761412272847024978657279 2 5 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c6 : k10Dfs 75 1619958321839693592777447891696091550426857600261350865652370208147089827254113538213527553899618300573150627686529573130 776761412272850323526123519 2 5 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c7_c2 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865649490575171778090824761498855199241864889649093403421961022021898 776761412272995459078815743 2 6 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c7_c5 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865650724703589768995356377725742117258546578501677316811348643094794 776761412273980621504643071 2 6 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c7_c6 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865651136079729099296866916468037756597440474785871954607811183452426 776761412275106521419874303 2 6 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c7_c8 : k10Dfs 74 1619958321839693592777447891696091550426857600261350865651958832007759899887993952629035275228267354261230200736264167690 776761412281861920911261695 2 6 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s_c7 : k10Dfs 75 1619958321839693592777447891696091550426857600261350865652370208147090201398532694924674614122163638455867997198804525322 776761412272854721589411839 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c7_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c7_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c7_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c7_c8

private theorem rep10_unsat_priv_s_c8 : k10Dfs 75 1619958321839693592777447891696091550426857600261350865652370208147090575542951851635821674344708976338585366711079477514 776761412272863517715988479 2 5 = true :=
  Eq.refl true

private theorem rep10_unsat_priv_s : k10Dfs 76 1619958321839693592777447891696091550426857600261350865652370208147090949687371008346968734567254314221302736223354429706 776761412272845925462835199 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c2
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep10_unsat_priv_s_c8

private theorem rep10_unsat_priv : k10Dfs 77 1619958321839693592777447891696091550426857600261350865652370208147090949687371008346968734567254314221302736223354429706 776761412272845925462835199 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep10_unsat_priv_s

theorem rep10_unsat : k10Dfs 77 1619958321839693592777447891696091550426857600261350865652370208147090949687371008346968734567254314221302736223354429706 776761412272845925462835199 2 3 = true := rep10_unsat_priv

private theorem rep11_unsat_priv_s_c2_c5_c4 : k10Dfs 73 1619958321689386867480059268281463730477613309636937790939594863087310527282561474982768149701784469366309206797265871114 631973656197419154161008639 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c5_c6 : k10Dfs 73 1619958321689386867480059268281463730477613310541563488106127639833958847662935755086439945466920583227912429753589768458 631973657062110282628726783 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c5_c7 : k10Dfs 73 1619958321689386867480059268281463730477613310993876336689394028207283007853122895138275843349488640158714041231751717130 631973658215031787252350975 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c5_c8 : k10Dfs 73 1619958321689386867480059268281463730477613311446189185272660416580607168043310035190111741232056697089515652709913665802 631973660520874796499599359 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c5 : k10Dfs 74 1619958321689386867480059268281463730477613311898502033855926804953931328233497175241947639114624754020317264188075614474 631973655909188778005102591 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c5_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c5_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c5_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c5_c8

private theorem rep11_unsat_priv_s_c2_c6_c4_c5 : k10Dfs 72 1619958321689386867480059268281461741184667670490369169411013651943280426968497027887536428665558547216051820502221791498 631973951346450233437454335 2 8 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c6_c4_c7 : k10Dfs 72 1619958321689386867480059268281462735831140490063653480175509945584960627880798622582971958630619650388499411881014010122 631974836790165771521097727 2 8 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c6_c4 : k10Dfs 73 1619958321689386867480059268281463730477613309636937790940006239226640828793100217278407488595680753560947003259806228746 631973656198545054076239871 2 7 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6_c4_c5
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6_c4_c7
  | 8, _ => exact Eq.refl true

private theorem rep11_unsat_priv_s_c2_c6_c7 : k10Dfs 73 1619958321689386867480059268281463730477613310993876336689805404346613309363661637433915182243384924353351837694292074762 631973658216157687167582207 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c6_c8 : k10Dfs 73 1619958321689386867480059268281463730477613311446189185273071792719937469553848777485751080125952981284153449172454023434 631973660522000696414830591 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c6 : k10Dfs 74 1619958321689386867480059268281463730477613311898502033856338181093261629744035917537586978008521038214955060650615972106 631973655910314677920333823 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6_c4
  | 5, _ => exact Eq.refl true
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6_c8

private theorem rep11_unsat_priv_s_c2_c8_c4 : k10Dfs 73 1619958321689386867480059268281463730477613309636937790940828991505301431814177701869686166383473321950222596184886944010 631973656205300453567627263 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c8_c6 : k10Dfs 73 1619958321689386867480059268281463730477613310541563488107361768251949752194551981973357962148609435811825819141210841354 631973657069991582035345407 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c8_c7 : k10Dfs 73 1619958321689386867480059268281463730477613310993876336690628156625273912384739122025193860031177492742627430619372790026 631973658222913086658969599 2 7 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c2_c8 : k10Dfs 74 1619958321689386867480059268281463730477613311898502033857160933371922232765113402128865655796313606604230653575696687370 631973655917070077411721215 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c8_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c8_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c8_c7
  | 8, _ => exact Eq.refl true

private theorem rep11_unsat_priv_s_c2 : k10Dfs 75 1619958321689386867480059268281463730477613311898502033857572309511252534275652144424504994690209890798868450038237045002 631973655908062878089871359 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2_c8

private theorem rep11_unsat_priv_s_c4 : k10Dfs 75 1619958321689386867480059268281463730477613311898502033857572309511253282564490457846799115135300566564303189062786949386 631973655908063702726737919 2 5 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c6 : k10Dfs 75 1619958321689386867480059268281463730477613311898502033857572309511254030853328771269093235580391242329737928087336853770 631973655908067001274204159 2 5 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c7 : k10Dfs 75 1619958321689386867480059268281463730477613311898502033857572309511254404997747927980240295802936580212455297599611805962 631973655908071399337492479 2 5 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s_c8 : k10Dfs 75 1619958321689386867480059268281463730477613311898502033857572309511254779142167084691387356025481918095172667111886758154 631973655908080195464069119 2 5 = true :=
  Eq.refl true

private theorem rep11_unsat_priv_s : k10Dfs 76 1619958321689386867480059268281463730477613311898502033857572309511255153286586241402534416248027255977890036624161710346 631973655908062603210915839 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c2
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c4
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep11_unsat_priv_s_c8

private theorem rep11_unsat_priv : k10Dfs 77 1619958321689386867480059268281463730477613311898502033857572309511255153286586241402534416248027255977890036624161710346 631973655908062603210915839 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep11_unsat_priv_s

theorem rep11_unsat : k10Dfs 77 1619958321689386867480059268281463730477613311898502033857572309511255153286586241402534416248027255977890036624161710346 631973655908062603210915839 2 3 = true := rep11_unsat_priv

private theorem rep12_unsat_priv_s_c2_c5 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265543813162050529666561560521177358345429213112662421606339125514 631971446875555094830514175 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c2_c6 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265955189301380831177100302816816697239325497307300218068879483146 631971446876680994745745407 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c2_c8 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366266777941580041434198177787408095375027118065696575810993960198410 631971446883436394237132799 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c2 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719371735708716529703734713921014349891213607456500556042 631971446874429194915282943 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c2_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c2_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c2_c8

private theorem rep12_unsat_priv_s_c4_c2 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366264309684744060373423783647056553462108831036294183771243267957002 631971446874570757041553407 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c4_c5 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265543813162051277955399873943471478790519888878097160630889029898 631971446875555919467380735 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c4_c6 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265955189301381579465938616239110817684416173072734957093429387530 631971446876681819382611967 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c4_c8 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366266777941580042182487016100830389495472208741462010550018510102794 631971446883437218873999359 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c4 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719372483997554843126028834366105025656648346481050460426 631971446874430019552149503 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c4_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c4_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c4_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c4_c8

private theorem rep12_unsat_priv_s_c5_c2 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366264309684744060747568202803767700522331376374176901140755542909194 631971446874571856557375487 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c5_c6 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265955189301381953610357772950257877906961510955452326605704339722 631971446876682918898434047 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c5_c8 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366266777941580042556631435257541536555694754079344727919530785054986 631971446883438318389821439 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c5 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719372858141973999837175894588650363539365715993325412618 631971446874431119067971583 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c5_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ => exact Eq.refl true
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c5_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c5_c8

private theorem rep12_unsat_priv_s_c6_c2 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366264309684744061121712621960478847582553921712059618510267817861386 631971446874574055589019647 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c6_c5 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265543813162052026244238187365765599235610564643531899655438934282 631971446875559218014846975 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c6_c8_c2 : k10Dfs 73 1619958321689386867480059268281463606146804206483538426183913222966773809444544433889832330739323018711834008695926366474 631971446955498111460442111 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c6_c8_c4 : k10Dfs 73 1619958321689386867480059268281463606146804207388164123350445999713422129824918713993504126504459132573437231652250263818 631971447171670893577371647 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c6_c8_c7 : k10Dfs 73 1619958321689386867480059268281463606146804208745102669100245164833394610395480134149011820152163303365842066086736109834 631971449189283526668713983 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c6_c8 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366266777941580042930775854414252683615917299417227445289043060007178 631971446883440517421465599 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c8_c2
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c8_c4
  | 5, _ => exact Eq.refl true
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c8_c7
  | 8, _ => exact Eq.refl true

private theorem rep12_unsat_priv_s_c6 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719373232286393156548322954811195701422083085505600364810 631971446874433318099615743 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c5
  | 6, _ => exact Eq.refl true
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6_c8

private theorem rep12_unsat_priv_s_c7_c2 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366264309684744061495857041117189994642776467049942335879780092813578 631971446874578453652307967 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c7_c5 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265543813162052400388657344076912659458155902526249269167713886474 631971446875563616078135295 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c7_c6 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265955189301382701899196086372551998352052186720887065630254244106 631971446876689515993366527 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c7_c8 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366266777941580043304920273570963830676139844755110162658555334959370 631971446883444915484753919 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c7 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719373606430812313259470015033741039304800455017875317002 631971446874437716162904063 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c7_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c7_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c7_c6
  | 7, _ => exact Eq.refl true
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c7_c8

private theorem rep12_unsat_priv_s_c8_c2 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366264309684744061870001460273901141702999012387825053249292367765770 631971446874587249778884607 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c8_c5 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265543813162052774533076500788059719680701240408966638679988838666 631971446875572412204711935 2 6 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c8_c6_c2 : k10Dfs 73 1619958321689386867480059268281463606146804206483538426183090470688113954712305262720847773396621126087993154795395555594 631971446948755906158919679 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c8_c6_c4 : k10Dfs 73 1619958321689386867480059268281463606146804207388164123349623247434762275092679542824519569161757239949596377751719452938 631971447164928688275849215 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c8_c6_c7 : k10Dfs 73 1619958321689386867480059268281463606146804208745102669099422412554734755663240962980027262809461410742001212186205298954 631971449182541321367191551 2 7 = true :=
  Eq.refl true

private theorem rep12_unsat_priv_s_c8_c6 : k10Dfs 74 1619958321689386867480059268281463606146804209649728366265955189301383076043615243083699058574597524603604435142529196298 631971446876698312119943167 2 6 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c6_c2
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c6_c4
  | 5, _ => exact Eq.refl true
  | 6, _ => exact Eq.refl true
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c6_c7
  | 8, _ => exact Eq.refl true

private theorem rep12_unsat_priv_s_c8 : k10Dfs 75 1619958321689386867480059268281463606146804209649728366267189317719373980575231469970617075256286377187517824530150269194 631971446874446512289480703 2 5 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c2
  | 3, _ => exact Eq.refl true
  | 4, _ => exact Eq.refl true
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8_c6
  | 7, _ => exact Eq.refl true
  | 8, _ => exact Eq.refl true

private theorem rep12_unsat_priv_s : k10Dfs 76 1619958321689386867480059268281463606146804209649728366267189317719374354719650626681764135478831715070235194042425221386 631971446874428920036327423 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c2
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c4
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep12_unsat_priv_s_c8

private theorem rep12_unsat_priv : k10Dfs 77 1619958321689386867480059268281463606146804209649728366267189317719374354719650626681764135478831715070235194042425221386 631971446874428920036327423 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep12_unsat_priv_s

theorem rep12_unsat : k10Dfs 77 1619958321689386867480059268281463606146804209649728366267189317719374354719650626681764135478831715070235194042425221386 631971446874428920036327423 2 3 = true := rep12_unsat_priv

private theorem rep13_unsat_priv_s_c4 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788055851837065696018641790529643089585228693407174697226 627135743595971640292278271 2 5 = true :=
  Eq.refl true

private theorem rep13_unsat_priv_s_c5 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788056225981484852729788850752188427467946062919449649418 627135743595972739808100351 2 5 = true :=
  Eq.refl true

private theorem rep13_unsat_priv_s_c6 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788056600125904009440935910974733765350663432431724601610 627135743595974938839744511 2 5 = true :=
  Eq.refl true

private theorem rep13_unsat_priv_s_c7 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788056974270323166152082971197279103233380801943999553802 627135743595979336903032831 2 5 = true :=
  Eq.refl true

private theorem rep13_unsat_priv_s_c8 : k10Dfs 75 1619958321651810186155677936635231916598174817211717445484656199788057348414742322863230031419824441116098171456274505994 627135743595988133029609471 2 5 = true :=
  Eq.refl true

private theorem rep13_unsat_priv_s : k10Dfs 76 1619958321651810186155677936635231916598174817211717445484656199788057722559161479574377091642369778998815540968549458186 627135743595970540776456191 2 4 = true := by
  refine k10Dfs_step_branch (by decide) (by decide) ?_
  intro c hc
  match c, hc with
  | 0, _ => exact Eq.refl true
  | 1, _ => exact Eq.refl true
  | 2, _ => exact Eq.refl true
  | 3, _ => exact Eq.refl true
  | 4, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep13_unsat_priv_s_c4
  | 5, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep13_unsat_priv_s_c5
  | 6, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep13_unsat_priv_s_c6
  | 7, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep13_unsat_priv_s_c7
  | 8, _ =>
    dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact rep13_unsat_priv_s_c8

private theorem rep13_unsat_priv : k10Dfs 77 1619958321651810186155677936635231916598174817211717445484656199788057722559161479574377091642369778998815540968549458186 627135743595970540776456191 2 3 = true :=
  k10Dfs_step_skip (by decide) (by decide) rep13_unsat_priv_s

theorem rep13_unsat : k10Dfs 77 1619958321651810186155677936635231916598174817211717445484656199788057722559161479574377091642369778998815540968549458186 627135743595970540776456191 2 3 = true := rep13_unsat_priv

end Erdos811.K24m9DfsCore
