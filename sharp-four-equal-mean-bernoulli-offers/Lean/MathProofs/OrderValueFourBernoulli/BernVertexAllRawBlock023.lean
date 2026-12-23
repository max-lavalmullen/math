import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0110000100011110 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 536870911) (.vertex 528480255)) (.splitQ (.vertex 536607743) (.splitZ (.vertex 510915583) (.vertex 528217087)))) (.splitP (.vertex 536870911) (.splitQ (.vertex 536607743) (.vertex 528220159))))
theorem AllVertexPart_r0110000100011110 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨158329674399744,175921860444160⟩,⟨158329674399744,175921860444160⟩,⟨105553116266496,123145302310912⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110000100011110 _ (by decide +kernel)
#print axioms AllVertexPart_r0110000100011110
private def cert_AllVertexPart_r0110000100011111 : BernAllVtxCert := (.vertex 536870911)
theorem AllVertexPart_r0110000100011111 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨158329674399744,175921860444160⟩,⟨158329674399744,175921860444160⟩,⟨123145302310912,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110000100011111 _ (by decide +kernel)
#print axioms AllVertexPart_r0110000100011111
private def cert_AllVertexPart_r011000010010 : BernAllVtxCert := (.vertex 511178751)
theorem AllVertexPart_r011000010010 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010010 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010010
end FourBernoulliIntervals
