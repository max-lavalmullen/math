import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r000101000 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 2147483647) (.vertex 4294967295)) (.vertex 4294967295)) (.splitQ (.splitZ (.vertex 1610612735) (.vertex 3758096383)) (.splitZ (.vertex 1610612735) (.vertex 3758096383))))
theorem AllVertexPart_r000101000 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000101000 _ (by decide +kernel)
#print axioms AllVertexPart_r000101000
private def cert_AllVertexPart_r000101001 : BernAllVtxCert := (.splitP (.vertex 4294967295) (.splitQ (.splitZ (.vertex 1610612735) (.vertex 3758096383)) (.splitZ (.splitE (.splitP (.vertex 2147483647) (.vertex 3758096383)) (.vertex 4294967295)) (.vertex 3758096383))))
theorem AllVertexPart_r000101001 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩,⟨140737488355328,211106232532992⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r000101001 _ (by decide +kernel)
#print axioms AllVertexPart_r000101001
end FourBernoulliIntervals
