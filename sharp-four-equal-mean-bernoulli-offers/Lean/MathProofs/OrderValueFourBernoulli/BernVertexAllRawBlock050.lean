import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011010010101 : BernAllVtxCert := (.splitE (.splitP (.splitQ (.vertex 3757833215) (.vertex 536607743)) .sym) (.splitP (.splitQ (.vertex 3757833215) (.splitZ (.vertex 536870911) .sym)) .sym))
theorem AllVertexPart_r011010010101 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010010101 _ (by decide +kernel)
#print axioms AllVertexPart_r011010010101
private def cert_AllVertexPart_r01101001011 : BernAllVtxCert := (.splitZ (.vertex 510915583) (.splitE (.splitP (.splitQ (.vertex 528217087) (.vertex 2675963903)) .sym) (.vertex 2675700735)))
theorem AllVertexPart_r01101001011 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01101001011 _ (by decide +kernel)
#print axioms AllVertexPart_r01101001011
private def cert_AllVertexPart_r0110100110 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 2130182143) (.vertex 4294967295)) (.splitZ (.vertex 1073215487) (.vertex 3212834815)))
theorem AllVertexPart_r0110100110 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110100110 _ (by decide +kernel)
#print axioms AllVertexPart_r0110100110
end FourBernoulliIntervals
