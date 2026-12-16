import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,791/960,1057/1280,275/512,35/64⟩ := coverOfChecked ⟨decode "XBDbbDbaBDbab", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨7/512,29/2048,1057/1280,1589/1920,275/512,35/64⟩ := coverOfChecked ⟨decode "Xbb", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,29/2048,791/960,1589/1920,275/512,35/64⟩ := joinCovers .delta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨29/2048,15/1024,791/960,1589/1920,275/512,35/64⟩ := coverOfChecked ⟨decode "DXbbb", by decide +kernel⟩
theorem frontier126 : LocalCover 1 ⟨7/512,15/1024,791/960,1589/1920,275/512,35/64⟩ := joinCovers .beta node2 node3 (by decide +kernel) (by decide +kernel)
theorem frontier127 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDXbaaDaaBDbab", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,135/256,35/64⟩ := coverOfChecked ⟨decode "XBDXbbbDbaBDbab", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,1589/1920,133/160,135/256,35/64⟩ := coverOfChecked ⟨decode "Xba", by decide +kernel⟩
theorem frontier128 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,135/256,35/64⟩ := joinCovers .delta node6 node7 (by decide +kernel) (by decide +kernel)
end PPT.Five
