import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem node0 : LocalCover 1 ⟨7/512,29/2048,1589/1920,133/160,65/128,265/512⟩ := coverOfChecked ⟨decode "DXBbbBbbXaa", by decide +kernel⟩
private theorem node1 : LocalCover 1 ⟨29/2048,15/1024,1589/1920,133/160,65/128,265/512⟩ := coverOfChecked ⟨decode "DXaaa", by decide +kernel⟩
private theorem node2 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,65/128,265/512⟩ := joinCovers .beta node0 node1 (by decide +kernel) (by decide +kernel)
private theorem node3 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,265/512,135/256⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
theorem frontier123 : LocalCover 1 ⟨7/512,15/1024,1589/1920,133/160,65/128,135/256⟩ := joinCovers .x node2 node3 (by decide +kernel) (by decide +kernel)
private theorem node5 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,65/128,265/512⟩ := coverOfChecked ⟨decode "BDXbbXaaDba", by decide +kernel⟩
private theorem node6 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,265/512,135/256⟩ := coverOfChecked ⟨decode "BDXbbbDba", by decide +kernel⟩
private theorem node7 : LocalCover 1 ⟨15/1024,1/64,791/960,1589/1920,65/128,135/256⟩ := joinCovers .x node5 node6 (by decide +kernel) (by decide +kernel)
private theorem node8 : LocalCover 1 ⟨15/1024,1/64,1589/1920,133/160,65/128,135/256⟩ := coverOfChecked ⟨decode "XBDaabBDaaa", by decide +kernel⟩
theorem frontier124 : LocalCover 1 ⟨15/1024,1/64,791/960,133/160,65/128,135/256⟩ := joinCovers .delta node7 node8 (by decide +kernel) (by decide +kernel)
end PPT.Five
