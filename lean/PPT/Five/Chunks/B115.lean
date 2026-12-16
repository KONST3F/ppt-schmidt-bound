import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,35/64,285/512⟩ := coverOfChecked ⟨decode "BDXBbbbbDba", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,285/512,145/256⟩ := coverOfChecked ⟨decode "BDbab", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,35/64,145/256⟩ := joinCovers .x node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,35/64,145/256⟩ := coverOfChecked ⟨decode "XBbaa", by decide +kernel⟩
private theorem node4 : LocalCover 1 ⟨7/512,15/1024,791/960,133/160,35/64,145/256⟩ := joinCovers .delta node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,35/64,145/256⟩ := coverOfChecked ⟨decode "DXBbaba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,35/64,145/256⟩ := joinCovers .beta node4 node5 (by decide +kernel) (by decide +kernel)
private theorem node7 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,145/256,75/128⟩ := coverOfChecked ⟨decode "BDXBbaaaDaa", by decide +kernel⟩
theorem frontier151 : LocalCover 1 ⟨7/512,1/64,791/960,133/160,35/64,75/128⟩ := joinCovers .x node6 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
