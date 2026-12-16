import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,1/64,49/60,791/960,55/128,15/32⟩ := coverOfChecked ⟨decode "XbBDbXabDbb", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,55/128,115/256⟩ := coverOfChecked ⟨decode "BDaab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,115/256,15/32⟩ := coverOfChecked ⟨decode "DXaBbaXaBba", by decide +kernel⟩
private theorem node3 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,115/256,15/32⟩ := coverOfChecked ⟨decode "DXaaXaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,115/256,15/32⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,55/128,15/32⟩ := joinCovers .x node1 node4 (by decide +kernel) (by decide +kernel)
theorem frontier47 : LocalCover 1 ⟨7/512,1/64,49/60,133/160,55/128,15/32⟩ := joinCovers .delta node0 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨3/256,7/512,133/160,161/192,25/64,55/128⟩ := coverOfChecked ⟨decode "XaBDaaa", by decide +kernel⟩
private theorem node8 : LocalCover 1 ⟨3/256,7/512,161/192,203/240,25/64,55/128⟩ := coverOfChecked ⟨decode "XaBDaaDaa", by decide +kernel⟩
private theorem node9 : LocalCover 1 ⟨3/256,7/512,133/160,203/240,25/64,55/128⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
private theorem node10 : LocalCover 1 ⟨7/512,1/64,133/160,203/240,25/64,55/128⟩ := coverOfChecked ⟨decode "DaXaBaa", by decide +kernel⟩
theorem frontier48 : LocalCover 1 ⟨3/256,1/64,133/160,203/240,25/64,55/128⟩ := joinCovers .beta node9 node10 (by decide +kernel) (by decide +kernel)
end PPT.Five
