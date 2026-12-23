import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100001101 : BernAllVtxCert := (.splitZ (.vertex 511178751) (.splitE (.vertex 528480255) (.splitP .sym (.splitQ (.vertex 528480255) .sym))))
theorem AllVertexPart_r01100001101 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100001101 _ (by decide +kernel)
#print axioms AllVertexPart_r01100001101
private def cert_AllVertexPart_r0110000111 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 519306239) (.splitE (.vertex 536607743) (.splitP (.vertex 536607743) .sym))) (.splitZ (.vertex 510915583) (.vertex 528217087)))
theorem AllVertexPart_r0110000111 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110000111 _ (by decide +kernel)
#print axioms AllVertexPart_r0110000111
end FourBernoulliIntervals
